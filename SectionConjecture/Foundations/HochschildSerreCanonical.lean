import SectionConjecture.Foundations.HochschildSerreEdge

/-!
# The canonical coefficients of the Hochschild–Serre edge map

The edge map `H²(G, M)₁ → H¹(G ⧸ N, V)` of `HochschildSerreEdge.lean` takes a discrete
`G ⧸ N`-module `V` with an equivariant identification `H¹(N, M) ≃ V` (`EdgeCoefficients`). This
file gives the canonical choice, `V = H¹(N, M)` itself:

* `conjHom`, `quotConjHom`: the action of `G` on the explicit `H¹(N, M)` by conjugation
  (TauCeti's `explicitConj1`), and its descent to `G ⧸ N` (`N` acts trivially,
  `explicitConj1_eq_id_of_mem`).
* `CanonicalV N M`: `H¹(N, M)` with the discrete topology and this action.
  `continuousSMul_canonicalV`: the action is continuous for a compact `N`. A cocycle on a compact
  group with discrete values is fixed exactly under conjugation by a neighbourhood of `1`.
* `EdgeCoefficients.canonical M` and `EdgeCoefficients.canonicalHom f hf`.

Used by step G3 (#704) at the finite levels `ℤ/p^m[T_n](1)` (draft §5, splitglobal.tex
l.124–126 and l.160–168).
-/

noncomputable section

namespace SectionConjecture.Foundations.HochschildSerre

open CategoryTheory TauCeti TauCeti.ContCohomology

section Canonical

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (N : Subgroup G)
  [N.Normal] (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- The action of `G` on the explicit `H¹(N, M)` by conjugation, `explicitConj1`. -/
def conjHom : G →* AddMonoid.End (H1 N M) where
  toFun g := explicitConj1 N g
  map_one' := explicitConj1_one N
  map_mul' g h := explicitConj1_mul N g h

/-- The conjugation action descends to `G ⧸ N`: `N` acts trivially on `H¹(N, M)`. -/
def quotConjHom : G ⧸ N →* AddMonoid.End (H1 N M) :=
  QuotientGroup.lift N (conjHom N M) fun n hn ↦ explicitConj1_eq_id_of_mem N ⟨n, hn⟩

theorem quotConjHom_mk (g : G) (x : H1 N M) :
    quotConjHom N M (g : G ⧸ N) x = explicitConj1 N g x :=
  rfl

/-- **`V = H¹(N, M)`**, with the discrete topology and the action of `G ⧸ N` by conjugation. -/
def CanonicalV : Type := H1 N M

namespace CanonicalV

instance : AddCommGroup (CanonicalV N M) := inferInstanceAs (AddCommGroup (H1 N M))

instance : TopologicalSpace (CanonicalV N M) := ⊥

instance : DiscreteTopology (CanonicalV N M) := ⟨rfl⟩

instance : DistribMulAction (G ⧸ N) (CanonicalV N M) :=
  DistribMulAction.compHom (H1 N M) (quotConjHom N M)

/-- The identity `H¹(N, M) ≃ V`. -/
def equiv : H1 N M ≃+ CanonicalV N M := AddEquiv.refl _

theorem mk_smul_equiv (g : G) (x : H1 N M) :
    (g : G ⧸ N) • equiv N M x = equiv N M (explicitConj1 N g x) :=
  rfl

end CanonicalV

/-- A continuous `1`-cocycle on a compact group with discrete values is fixed under conjugation
by every element of a neighbourhood of `1`. -/
theorem eventually_smul_cocycle_eq [CompactSpace N] (c : Z1 N M) :
    ∀ᶠ g in nhds (1 : G), ∀ n : N,
      g • (c : N → M) (Subgroup.inverseConjugationHom N g n) = (c : N → M) n := by
  have hc : Continuous (c : N → M) := c.2.1
  have hF : Continuous fun z : G × N ↦
      z.1 • (c : N → M) (Subgroup.inverseConjugationHom N z.1 z.2) := by
    refine continuous_fst.smul (hc.comp ?_)
    have : Continuous fun z : G × N ↦ z.1⁻¹ * (z.2 : G) * z.1 :=
      (continuous_fst.inv.mul (continuous_subtype_val.comp continuous_snd)).mul continuous_fst
    refine (this.subtype_mk fun z ↦ ?_).congr fun z ↦ ?_
    · simpa only [inv_inv] using Subgroup.Normal.conj_mem ‹N.Normal› _ z.2.2 z.1⁻¹
    · exact (Subgroup.inverseConjugationHom_apply N z.1 z.2).symm
  have key := (isCompact_univ (X := N)).eventually_forall_of_forall_eventually
    (P := fun g n ↦ g • (c : N → M) (Subgroup.inverseConjugationHom N g n) = (c : N → M) n)
    (x₀ := (1 : G)) fun n _ ↦ by
      have h1 : ∀ᶠ z in nhds ((1 : G), n), z.1 • (c : N → M)
          (Subgroup.inverseConjugationHom N z.1 z.2) =
            (1 : G) • (c : N → M) (Subgroup.inverseConjugationHom N 1 n) :=
        hF.continuousAt.eventually_mem ((isOpen_discrete {_}).mem_nhds rfl) |>.mono
          fun z hz ↦ hz
      have h2 : ∀ᶠ z in nhds ((1 : G), n), (c : N → M) z.2 = (c : N → M) n :=
        (hc.comp continuous_snd).continuousAt.eventually_mem
          ((isOpen_discrete {_}).mem_nhds rfl) |>.mono fun z hz ↦ hz
      refine (h1.and h2).mono fun z ⟨hz1, hz2⟩ ↦ ?_
      rw [hz1, hz2, one_smul, Subgroup.inverseConjugationHom_one]
      rfl
  exact key.mono fun g hg n ↦ hg n (Set.mem_univ n)

/-- **The action of `G ⧸ N` on `H¹(N, M)` is continuous** (for the discrete topology), for a
compact `N`: the stabilisers are open. -/
theorem continuousSMul_canonicalV [CompactSpace N] :
    ContinuousSMul (G ⧸ N) (CanonicalV N M) := by
  rw [continuousSMul_iff_stabilizer_isOpen]
  intro v
  rw [← (QuotientGroup.isQuotientMap_mk N).isOpen_preimage]
  set S := (MulAction.stabilizer (G ⧸ N) v).comap (QuotientGroup.mk' N)
  change IsOpen (S : Set G)
  induction v using QuotientAddGroup.induction_on with
  | H c =>
    refine Subgroup.isOpen_of_mem_nhds S (Filter.mem_of_superset
      (eventually_smul_cocycle_eq N M c) fun g hg ↦ ?_)
    change (g : G ⧸ N) • CanonicalV.equiv N M (c : H1 N M) = CanonicalV.equiv N M (c : H1 N M)
    rw [CanonicalV.mk_smul_equiv, explicitConj1_apply_eq_smul, smul_mk]
    congr 2
    exact Subtype.ext (funext fun n ↦ hg n)

/-- **The canonical edge coefficients** `V = H¹(N, M)`, for a compact `N`. -/
def EdgeCoefficients.canonical [CompactSpace N] : EdgeCoefficients G N :=
  haveI := continuousSMul_canonicalV N M
  { M := M
    V := CanonicalV N M
    e := (explicitH1AddEquivContinuousCohomology N M).symm.trans (CanonicalV.equiv N M)
    e_conj := fun g x ↦ by
      obtain ⟨y, rfl⟩ := (explicitH1AddEquivContinuousCohomology N M).surjective x
      simp only [AddEquiv.trans_apply, AddEquiv.symm_apply_apply, conj_apply]
      rfl }

end Canonical

section CanonicalHom

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (N : Subgroup G)
  [N.Normal] {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M] {M' : Type} [AddCommGroup M'] [TopologicalSpace M']
  [DiscreteTopology M'] [DistribMulAction G M'] [ContinuousSMul G M']

/-- A `G`-map as an `N`-map. -/
def restrictHom (f : M →+[G] M') : M →+[N] M' :=
  { f.toAddMonoidHom with map_smul' := fun n m ↦ f.map_smul (n : G) m }

/-- The map `H¹(N, M) → H¹(N, M')` induced by a `G`-map, on the canonical coefficients. -/
def canonicalU (f : M →+[G] M') : CanonicalV N M →+ CanonicalV N M' :=
  explicitCoeff1 N M (restrictHom N f) continuous_of_discreteTopology

theorem canonicalU_smul (f : M →+[G] M') (q : G ⧸ N) (v : CanonicalV N M) :
    canonicalU N f (q • v) = q • canonicalU N f v := by
  induction q using QuotientGroup.induction_on with
  | H g =>
    induction v using QuotientAddGroup.induction_on with
    | H c =>
      change explicitCoeff1 N M (restrictHom N f) continuous_of_discreteTopology
          (explicitConj1 N g (c : H1 N M)) =
        explicitConj1 N g
          (explicitCoeff1 N M (restrictHom N f) continuous_of_discreteTopology (c : H1 N M))
      rw [explicitConj1_apply_eq_smul, explicitConj1_apply_eq_smul, smul_mk, explicitCoeff1_mk,
        explicitCoeff1_mk, smul_mk]
      congr 1
      exact Subtype.ext (funext fun n ↦ f.map_smul g _)

/-- **The morphism of canonical edge coefficients** induced by a map of discrete `G`-modules:
`f` on `M`, and the induced map on `H¹(N, ·)`. -/
def EdgeCoefficients.canonicalHom [CompactSpace N] (f : M →+[G] M') :
    (EdgeCoefficients.canonical N M).Hom (EdgeCoefficients.canonical N M') where
  f := f.toAddMonoidHom
  f_smul := f.map_smul
  u := canonicalU N f
  u_smul := canonicalU_smul N f
  e_comm x := by
    obtain ⟨y, rfl⟩ := (explicitH1AddEquivContinuousCohomology N M).surjective x
    have h := explicitH1AddEquivContinuousCohomology_coeffMap N M M' (restrictHom N f) y
    change canonicalU N f ((explicitH1AddEquivContinuousCohomology N M).symm
        (explicitH1AddEquivContinuousCohomology N M y)) =
      (explicitH1AddEquivContinuousCohomology N M').symm
        (TauCeti.ContinuousCohomology.coeffMap
          (ofDiscreteModuleMap (restrictHom N f).toAddMonoidHom.toIntLinearMap
            fun g m ↦ map_smul (restrictHom N f) g m) 1
          (explicitH1AddEquivContinuousCohomology N M y))
    rw [h, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
    rfl

theorem EdgeCoefficients.canonicalHom_f [CompactSpace N] (f : M →+[G] M') :
    (EdgeCoefficients.canonicalHom N f).f = f.toAddMonoidHom :=
  rfl

end CanonicalHom

end SectionConjecture.Foundations.HochschildSerre

end
