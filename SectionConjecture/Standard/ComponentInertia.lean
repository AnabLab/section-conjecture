import SectionConjecture.PartI.MarkedSection
import SectionConjecture.Standard.SpecializationKernel
import SectionConjecture.Standard.SturdyModel

/-!
# Characters of the kernel of specialization on a regular chart

Let `F/k` be the function field of a curve over a finite extension `k` of `ℚ_p`, `E ⊆ Ω` a finite
extension of `F` fixed by `inertiaKernel k F`, and `𝒳` a sturdy model of the curve of `E` over the
valuation ring `O` of its field of constants. Let `f` be a continuous character of the kernel of
specialization with values in `ℚ_ℓ` that is trivial on `inertiaKernel k F` and on the inertia
groups of the valuation rings over `ℤ_p` lying over the components of `𝒳` through the centre of a
valuation ring `W'` of `Ω` over `ℤ_p`. Then `f` is trivial on the inertia group of `W'`
(`eq_zero_of_component_inertia`; Pop and Stix, *Arithmetic in the fundamental group of a p-adic
curve*, arXiv:1111.1354v1, Corollary 10, p. 11, and Proposition 17, p. 13).

Here this is deduced from two local statements about the centre of `W'`, taken as hypotheses of
`eq_zero_of_component_inertia_of_chart`:

* a regular local chart: a finite extension `L` of `E` in `Ω` and a regular local ring `B` with
  fraction field `L`, dominated by `W'`, such that every valuation ring of `Ω` centred at a
  height-one prime of `B` is trivial on the constants of `E` but not on `E`, or lies over a
  component of `𝒳` through the centre of `W'`;
* purity for such a ring: the inertia group of `W'` over `L` lies in every closed subgroup that
  contains the inertia groups over `L` of the valuation rings centred at height-one primes.

Apply purity to the preimage in `Gal(Ω/L)` of the kernel of `f`, which is closed. The inertia
groups at the height-one primes lie in it. A valuation of the first kind lies over a place of
`F/k`, so its inertia group lies in `inertiaKernel k F`. A valuation of the second kind lies over
`ℤ_p`, so its inertia group over `E` lies in the kernel of specialization and is killed by
hypothesis. An element `n` of the kernel of specialization fixes `E`, and as `L/E` is finite some
positive power `n ^ j` fixes `L`. If `n` lies in the inertia group of `W'`, so does `n ^ j`, hence
`j • f n = 0`, and `f n = 0` since `ℚ_ℓ` is torsion-free.
-/

noncomputable section

namespace SectionConjecture.Standard

open _root_.ValuationSubring
open OAI.NumberTheory.Transcendence (continuous_krull_iff eventually_krull_apply_eq)

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra ℚ_[p] k] {F : Type} [Field F]
  [Algebra k F] {E : IntermediateField F (Ω F)}

/-- The kernel of specialization fixes `E` if `inertiaKernel` does: both kinds of generators fix
`E`, and the subgroup fixing `E` is closed. -/
theorem specializationKernel_le_fixingSubgroup [FiniteDimensional F E]
    (het : E ≤ IntermediateField.fixedField (inertiaKernel k F)) :
    specializationKernel p k E ≤ E.fixingSubgroup := by
  have hle : inertiaKernel k F ≤ E.fixingSubgroup := (IntermediateField.le_iff_le _ _).mp het
  refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).mpr ?_)
    (IntermediateField.fixingSubgroup_isClosed E)
  rintro σ (⟨hσ, -⟩ | hσ)
  exacts [hσ, hle hσ]

/-- Restriction of scalars along a tower `K ⊆ L ⊆ M` of fields is continuous for the Krull
topologies. -/
theorem continuous_restrictScalarsHom (K L M : Type*) [Field K] [Field L] [Field M] [Algebra K L]
    [Algebra K M] [Algebra L M] [IsScalarTower K L M] :
    Continuous (AlgEquiv.restrictScalarsHom K : Gal(M / L) →* Gal(M / K)) :=
  continuous_krull_iff.mpr fun _ hx σ => eventually_krull_apply_eq (hx.tower_top L) σ

/-- An automorphism of `Ω` over `F` that fixes `E` has a positive power that fixes a given finite
extension `L` of `E` in `Ω`: the subgroup fixing `L` is open in the compact group `Gal(Ω/E)`, so
it has finite index. -/
theorem exists_pow_fixes [CharZero F] (L : IntermediateField E (Ω F)) [FiniteDimensional E L]
    {σ : Gal(Ω F / F)} (hσ : σ ∈ E.fixingSubgroup) :
    ∃ j : ℕ, 0 < j ∧ ∀ x ∈ L, (σ ^ j) x = x := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have : IsAlgClosure E (Ω F) := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := F) E⟩
  have : IsGalois E (Ω F) := IsAlgClosure.isGalois E (Ω F)
  have : Finite (Gal(Ω F / E) ⧸ L.fixingSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _ L.fixingSubgroup_isOpen
  obtain ⟨j, hj, -, hmem⟩ := L.fixingSubgroup.exists_pow_mem_of_index_ne_zero
    Subgroup.index_ne_zero_of_finite (E.fixingSubgroupEquiv ⟨σ, hσ⟩)
  refine ⟨j, hj, fun x hx => ?_⟩
  rw [← map_pow] at hmem
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hmem x hx

/-- A valuation ring of `Ω` that induces on the constants of `E` the same valuation ring as a
valuation ring over `ℤ_p` lies over `ℤ_p`, as `ℤ_p` and `p⁻¹` lie in the constants. -/
theorem LiesOverPadic.of_comap_constants {V W : ValuationSubring (Ω F)} (hW : LiesOverPadic p k W)
    (h : (V.comap (algebraMap E (Ω F))).comap (algebraMap (algebraicClosure k E) E) =
      (W.comap (algebraMap E (Ω F))).comap (algebraMap (algebraicClosure k E) E)) :
    LiesOverPadic p k V := by
  have hmem (x : algebraicClosure k E) : ((x : E) : Ω F) ∈ V ↔ ((x : E) : Ω F) ∈ W :=
    SetLike.ext_iff.mp h x
  refine ⟨fun a ha => ?_, fun hp => hW.2 ?_⟩
  · exact (hmem (algebraMap k (algebraicClosure k E) (algebraMap ℚ_[p] k a))).mpr (hW.1 a ha)
  · have h := (hmem (p : algebraicClosure k E)⁻¹).mp (by simpa using hp)
    simpa using h

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- **Inertia comes from the components through the centre, on a regular chart** (Pop–Stix,
arXiv:1111.1354v1, Corollary 10, p. 11). Let `W'` be a valuation ring of `Ω` over `ℤ_p`, and `f`
a continuous character of the kernel of specialization with values in `ℚ_ℓ` that is trivial on
`inertiaKernel` and on the inertia groups of the valuation rings over `ℤ_p` lying over the
components of the sturdy model `𝒳` through the centre of `W'`. Then `f` is trivial on the inertia
group of `W'`, provided that `W'` dominates a regular local chart (`hchart`) and that purity holds
for regular local rings (`hpurity`), as in the module docstring. Here `O` is the valuation ring
that the valuation rings over `ℤ_p` induce on the constants of `E` (`hO`). -/
theorem eq_zero_of_component_inertia_of_chart (hF : IsCurveFunctionField k F)
    [FiniteDimensional F E] (het : E ≤ IntermediateField.fixedField (inertiaKernel k F))
    {O : ValuationSubring (algebraicClosure k E)}
    (hO : ∀ V : ValuationSubring (Ω F), LiesOverPadic p k V →
      (V.comap (algebraMap E (Ω F))).comap (algebraMap (algebraicClosure k E) E) = O)
    (𝒳 : SturdyModel (algebraicClosure k E) E O)
    (hchart : ∀ {K M C : Type} [Field K] [CharZero K] [Field M] [Algebra K M] [Field C]
      [Algebra M C] [IsAlgClosure M C] {O : ValuationSubring K}
      (X : SturdyModel K M O) (W : ValuationSubring C),
      (W.comap (algebraMap M C)).comap (algebraMap K M) = O →
      ∃ (L : IntermediateField M C) (_ : FiniteDimensional M L) (B : Subring L)
        (_ : IsRegularLocalRing B) (_ : IsFractionRing B L),
        (∀ b : B, algebraMap L C b.val ∈ W) ∧
        (∀ b : B, algebraMap L C b.val ∈ W.nonunits ↔ b ∈ IsLocalRing.maximalIdeal B) ∧
        ∀ (P : Ideal B), P.IsPrime → P.height = 1 →
          ∀ V : ValuationSubring C, (∀ b : B, algebraMap L C b.val ∈ V) →
            (∀ b : B, algebraMap L C b.val ∈ V.nonunits ↔ b ∈ P) →
            ((V.comap (algebraMap M C)).comap (algebraMap K M) = ⊤ ∧
              V.comap (algebraMap M C) ≠ ⊤) ∨
            V.comap (algebraMap M C) ∈ X.through (W.comap (algebraMap M C)))
    (hpurity : ∀ {L C : Type} [Field L] [CharZero L] [Field C] [Algebra L C] [IsAlgClosure L C]
      (B : Subring L) [IsRegularLocalRing B] [IsFractionRing B L] (W : ValuationSubring C),
      (∀ b : B, algebraMap L C b.val ∈ W) →
      (∀ b : B, algebraMap L C b.val ∈ W.nonunits ↔ b ∈ IsLocalRing.maximalIdeal B) →
      ∀ (H : Subgroup Gal(C/L)), IsClosed (H : Set Gal(C/L)) →
      (∀ (P : Ideal B), P.IsPrime → P.height = 1 →
        ∀ V : ValuationSubring C, (∀ b : B, algebraMap L C b.val ∈ V) →
          (∀ b : B, algebraMap L C b.val ∈ V.nonunits ↔ b ∈ P) → inertiaIn L V ≤ H) →
      inertiaIn L W ≤ H)
    (f : specializationKernel p k E →* Multiplicative ℚ_[ℓ])
    (hf : Continuous fun n => (f n).toAdd)
    (hker : ∀ n : specializationKernel p k E, (n : Gal(Ω F / F)) ∈ inertiaKernel k F →
      (f n).toAdd = 0)
    {W' : ValuationSubring (Ω F)} (hW' : LiesOverPadic p k W')
    (hcomp : ∀ V : ValuationSubring (Ω F), LiesOverPadic p k V →
      V.comap (algebraMap E (Ω F)) ∈ 𝒳.through (W'.comap (algebraMap E (Ω F))) →
      ∀ n : specializationKernel p k E, (n : Gal(Ω F / F)) ∈ inertiaIn F V → (f n).toAdd = 0)
    (n : specializationKernel p k E) (hn : (n : Gal(Ω F / F)) ∈ inertiaIn F W') :
    (f n).toAdd = 0 := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have : CharZero (algebraicClosure k E) :=
    charZero_of_injective_algebraMap (algebraMap k (algebraicClosure k E)).injective
  have : IsAlgClosure E (Ω F) := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := F) E⟩
  obtain ⟨L, hLfin, B, hBreg, hBfrac, hB, hc, hcases⟩ := hchart 𝒳 W' (hO W' hW')
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap E L).injective
  have : IsScalarTower F L (Ω F) := .of_algebraMap_eq fun _ => rfl
  have : IsAlgClosure L (Ω F) := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := F) L⟩
  let N := specializationKernel p k E
  let ρ : Gal(Ω F / L) →* Gal(Ω F / F) := AlgEquiv.restrictScalarsHom F
  -- the preimage of the kernel of `f`
  let H : Subgroup Gal(Ω F / L) := (f.ker.map N.subtype).comap ρ
  have hH : IsClosed (H : Set Gal(Ω F / L)) := by
    have h1 : IsClosed (f.ker : Set N) := by
      convert (isClosed_singleton (x := (0 : ℚ_[ℓ]))).preimage hf using 1
      ext m
      simp [MonoidHom.mem_ker]
    have h2 := (isClosed_specializationKernel p E).isClosedMap_subtype_val _ h1
    rw [Subgroup.coe_comap, Subgroup.coe_map]
    exact h2.preimage (continuous_restrictScalarsHom F L (Ω F))
  have hmemH {σ : Gal(Ω F / L)} (hσ : ρ σ ∈ N) (h0 : (f ⟨ρ σ, hσ⟩).toAdd = 0) : σ ∈ H :=
    ⟨⟨ρ σ, hσ⟩, MonoidHom.mem_ker.mpr (toAdd_eq_zero.mp h0), rfl⟩
  -- the inertia groups at the height-one primes lie in `H`
  have hgen (P : Ideal B) (hP : P.IsPrime) (hP1 : P.height = 1) (V : ValuationSubring (Ω F))
      (hBV : ∀ b : B, algebraMap L (Ω F) b.val ∈ V)
      (hcV : ∀ b : B, algebraMap L (Ω F) b.val ∈ V.nonunits ↔ b ∈ P) : inertiaIn L V ≤ H := by
    intro σ hσ
    have hτ : ρ σ ∈ inertiaIn F V := by
      have h := mem_inertiaIn_iff.mp hσ
      exact mem_inertiaIn_iff.mpr h
    rcases hcases P hP hP1 V hBV hcV with ⟨hK, hE⟩ | hv
    · have hk (a : k) : algebraMap k (Ω F) a ∈ V := by
        have h : algebraMap k (algebraicClosure k E) a ∈
            (V.comap (algebraMap E (Ω F))).comap (algebraMap (algebraicClosure k E) E) := by
          rw [hK]
          exact ValuationSubring.mem_top _
        exact h
      rcases PartI.forall_mem_or_exists_liesOver hF V hk with hall | ⟨Q, hQ⟩
      · exact absurd (top_unique fun x _ => hall _) hE
      · have hτK : ρ σ ∈ inertiaKernel k F :=
          Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure
            ⟨V, Q, hQ, Subgroup.mem_map.mp hτ⟩)
        have hτN := inertiaKernel_le_specializationKernel p E hτK
        exact hmemH hτN (hker ⟨ρ σ, hτN⟩ hτK)
    · have hV : LiesOverPadic p k V :=
        hW'.of_comap_constants ((𝒳.comap_eq (𝒳.through_subset _ hv)).trans (hO W' hW').symm)
      have hτE : ρ σ ∈ E.fixingSubgroup := by
        refine (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx => ?_
        have h := σ.commutes (algebraMap E L ⟨x, hx⟩)
        rw [← IsScalarTower.algebraMap_apply] at h
        exact h
      have hτN := mem_specializationKernel p E hV hτ hτE
      exact hmemH hτN (hcomp V hV hv ⟨ρ σ, hτN⟩ hτ)
  have hI := hpurity B W' hB hc H hH hgen
  -- a positive power of `n` fixes `L`, and lies in the inertia group of `W'` over `L`
  obtain ⟨j, hj, hfix⟩ := exists_pow_fixes L (specializationKernel_le_fixingSubgroup het n.2)
  let σ : Gal(Ω F / L) :=
    AlgEquiv.ofRingEquiv (f := ((n : Gal(Ω F / F)) ^ j).toRingEquiv) fun x => hfix x x.2
  have hσ : σ ∈ inertiaIn L W' := by
    have h := mem_inertiaIn_iff.mp (pow_mem hn j)
    exact mem_inertiaIn_iff.mpr h
  obtain ⟨m, hm, hmσ⟩ := Subgroup.mem_map.mp (Subgroup.mem_comap.mp (hI hσ))
  have hmn : m = n ^ j := Subtype.ext (hmσ.trans (by rw [SubgroupClass.coe_pow]; rfl))
  rw [hmn, MonoidHom.mem_ker, map_pow] at hm
  have h0 : (j : ℚ_[ℓ]) * (f n).toAdd = 0 := by
    rw [← nsmul_eq_mul, ← toAdd_pow, hm, toAdd_one]
  exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hj.ne')

end SectionConjecture.Standard
