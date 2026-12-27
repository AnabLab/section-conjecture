import SectionConjecture.Standard.NodeInvariantValuation
import SectionConjecture.Standard.NormalModelChart
import SectionConjecture.Standard.PositiveGenusComponents

/-!
# Automorphisms of the function field and the local rings of a normal model

Let `σ` be an automorphism of the function field of a normal model `𝒳` that preserves the constants
and `O` and permutes the valuations of the components. The local-ring comparison needed to extend
`σ` to `𝒳` is `exists_mul_eq_of_automorphism`: if `w` has a closed point `y'` as its centre
and `σ⁻¹(w)` has a closed point `y`, then `σ⁻¹` maps the local ring at `y'` into that at `y`.
-/

noncomputable section

namespace SectionConjecture.SmoothProjCurve.NormalModel

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing Polynomial

variable {K : Type} [Field K] {O : ValuationSubring K} [IsDiscreteValuationRing O]
  {X : SmoothProjCurve K} {F : Type} [Field F] [Algebra K F]

/-- **Automorphisms and local rings.** Let `σ` be an automorphism of the function field that
preserves the constants and `O`, and such that `σ⁻¹(v)` is a component valuation for every component
valuation `v`. Let `w` be a valuation ring whose centre is the closed point `ι' p'`, and suppose
that the centre of `σ⁻¹(w)` is the closed point `ι p`. Then `σ⁻¹` maps the coordinate ring of the
chart `ι'` into the local ring at `ι p`.

By `BirationalLocalRing.exists_mul_eq_of_forall_valuationSubring` it is enough to consider a
valuation ring `u` with centre `ι p` such that the centre `z` of `σ(u)` specializes to `ι' p'`. If
`z ≠ ι' p'`, then `z` is the generic point of a component, so `σ(u)` and therefore `u` are component
valuations, but the centre of `u` is closed. This is the automorphism step before applying the
local invariant-valuation construction in the fixed-node case of Pop–Stix, arXiv:1111.1354v1,
§5.2; the algebraic form of Zariski's main theorem is Stacks Project, Tag 00Q9. -/
theorem exists_mul_eq_of_automorphism (𝒳 : X.NormalModel O) (η : SAV.spec K F ⟶ X.toOver)
    (hη : Flat η.left ∧ Mono η.left) (σ : F ≃+* F) (τ : K ≃+* K)
    (hτ : ∀ a, σ (algebraMap K F a) = algebraMap K F (τ a)) (hO : ∀ a, τ a ∈ O ↔ a ∈ O)
    (hcomp : ∀ v, (∃ ξ, 𝒳.IsComponentValuation η v ξ) →
      ∃ ξ, 𝒳.IsComponentValuation η (v.comap (σ : F →+* F)) ξ)
    {S S' : Type} [CommRing S] [Algebra O S] {ι : Spec (.of S) ⟶ 𝒳.sch.left} {j : S →+* F}
    (h : Chart 𝒳 η S ι j) [CommRing S'] [Algebra O S'] {ι' : Spec (.of S') ⟶ 𝒳.sch.left}
    {j' : S' →+* F} (h' : Chart 𝒳 η S' ι' j') {p : PrimeSpectrum S} {p' : PrimeSpectrum S'}
    (hp : IsClosed {ι p}) (hp' : IsClosed {ι' p'}) (hpO : 𝒳.sch.hom.base (ι p) = closedPoint O)
    (hpO' : 𝒳.sch.hom.base (ι' p') = closedPoint O) {w : ValuationSubring F}
    (hSw : ∀ s, j s ∈ w.comap (σ : F →+* F))
    (hpw : ∀ s, (w.comap (σ : F →+* F)).valuation (j s) < 1 ↔ s ∈ p.asIdeal)
    (hSw' : ∀ s, j' s ∈ w) (hpw' : ∀ s, w.valuation (j' s) < 1 ↔ s ∈ p'.asIdeal) (x : S') :
    ∃ a s, s ∉ p.asIdeal ∧ σ.symm (j' x) * j s = j a := by
  have := h.finiteType
  have := h'.finiteType
  have := h'.isOpenImmersion
  have hpm := h.isMaximal hp
  have hpm' := h'.isMaximal hp'
  have hpO1 := h.base_eq_iff.mp hpO
  have hpO1' := h'.base_eq_iff.mp hpO'
  let : Algebra O F := ((algebraMap K F).comp (algebraMap O K)).toAlgebra
  have hOF (o : O) : algebraMap O F o = algebraMap K F o := rfl
  have hτ' (a : K) : σ.symm (algebraMap K F a) = algebraMap K F (τ.symm a) := by
    rw [RingEquiv.symm_apply_eq, hτ, τ.apply_symm_apply]
  have hO' (a : K) : τ.symm a ∈ O ↔ a ∈ O := by rw [← hO, τ.apply_symm_apply]
  let t : O ≃+* O :=
    { toFun := fun x => ⟨τ x, (hO x).mpr x.2⟩
      invFun := fun x => ⟨τ.symm x, (hO' x).mpr x.2⟩
      left_inv := fun x => Subtype.ext (τ.symm_apply_apply _)
      right_inv := fun x => Subtype.ext (τ.apply_symm_apply _)
      map_mul' := fun _ _ => Subtype.ext (map_mul τ _ _)
      map_add' := fun _ _ => Subtype.ext (map_add τ _ _) }
  have ht (o : O) : σ (algebraMap K F o) = algebraMap K F (t o) := hτ o
  have ht' (o : O) : σ.symm (algebraMap K F o) = algebraMap K F (t.symm o) := hτ' o
  let jS : S →ₐ[O] F := { j with commutes' := h.apply_algebraMap }
  have hjS (s : S) : jS s = j s := rfl
  let S₀ : Subalgebra O F := jS.range
  have hS₀ (s : S) : j s ∈ S₀ := ⟨s, rfl⟩
  have hSn : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing O S
  have hS₀n : IsNoetherianRing S₀ :=
    isNoetherianRing_of_surjective S S₀ jS.rangeRestrict.toRingHom jS.rangeRestrict_surjective
  -- the generators of the image of `S'`
  obtain ⟨G, hG⟩ := h'.finiteType.out
  let g : S' →+* F := (σ.symm : F →+* F).comp j'
  have hg (s : S') : g s = σ.symm (j' s) := rfl
  have hgO (o : O) : g (algebraMap O S' o) = algebraMap O F (t.symm o) := by
    rw [hg, h'.apply_algebraMap, ht']
    rfl
  have hσg (s : S') : σ (g s) = j' s := σ.apply_symm_apply _
  have hadj (s : S') : g s ∈ Algebra.adjoin O (g '' G) := by
    have hs : s ∈ Algebra.adjoin O (G : Set S') := hG ▸ Algebra.mem_top
    induction hs using Algebra.adjoin_induction with
    | mem s hs => exact Algebra.subset_adjoin ⟨s, hs, rfl⟩
    | algebraMap o => exact hgO o ▸ Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => exact map_add g x y ▸ add_mem hx hy
    | mul x y _ _ hx hy => exact map_mul g x y ▸ mul_mem hx hy
  have hadj' (z : F) (hz : z ∈ Algebra.adjoin O (g '' G)) : ∃ s, z = g s := by
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨s, -, rfl⟩ := hz
      exact ⟨s, rfl⟩
    | algebraMap o => exact ⟨algebraMap O S' (t o), by rw [hgO, t.symm_apply_apply]⟩
    | add x y _ _ hx hy =>
      obtain ⟨s, rfl⟩ := hx
      obtain ⟨s', rfl⟩ := hy
      exact ⟨s + s', (map_add g _ _).symm⟩
    | mul x y _ _ hx hy =>
      obtain ⟨s, rfl⟩ := hx
      obtain ⟨s', rfl⟩ := hy
      exact ⟨s * s', (map_mul g _ _).symm⟩
  have hwg (s : S') : (w.comap (σ : F →+* F)).valuation (g s) < 1 ↔ s ∈ p'.asIdeal := by
    rw [NodeMiddle.valuation_comap_lt_one_iff, hσg, hpw']
  have key := BirationalLocalRing.exists_mul_eq_of_forall_valuationSubring S₀
    (G.finite_toSet.image g) (w.comap (σ : F →+* F)) ?_ ?_ ?_ ?_ ?_ ?_ (g x) (hadj x)
  · obtain ⟨_, ⟨a, rfl⟩, _, ⟨s, rfl⟩, hs1, hs2⟩ := key
    exact ⟨a, s, fun hs => ((hpw s).mpr hs).ne hs1, hs2⟩
  · rintro _ ⟨s, rfl⟩
    exact hSw s
  · rintro _ ⟨s, -, rfl⟩
    change σ (g s) ∈ w
    exact hσg s ▸ hSw' s
  · rintro _ ⟨s, rfl⟩ hs
    have hsp : s ∉ p.asIdeal := fun h1 => ((hpw s).mpr h1).ne hs
    obtain ⟨b, i, hi, hb⟩ := hpm.exists_inv hsp
    refine ⟨j b, hS₀ b, ?_⟩
    have h1 : j s * j b - 1 = j (-i) := by
      rw [← map_mul, ← map_one j, ← map_sub, ← hb]
      congr 1
      ring
    change (w.comap (σ : F →+* F)).valuation (j s * j b - 1) < 1
    rw [h1, hpw]
    exact neg_mem hi
  · rintro _ ⟨s, -, rfl⟩
    obtain ⟨q, hq, hqs⟩ := BirationalLocalRing.exists_monic_aeval_mem p'.asIdeal hpO1' s
    refine ⟨q.map (t.symm : O →+* O), hq.map _, ?_⟩
    have h1 : aeval (g s) (q.map (t.symm : O →+* O)) = g (aeval s q) := by
      rw [aeval_def, eval₂_map, aeval_def, hom_eval₂]
      congr 1
      exact RingHom.ext fun o => (hgO o).symm
    rw [h1, hwg]
    exact hqs
  · rintro z ⟨q, hq, hqz⟩
    obtain ⟨q', hq', -, hqm⟩ := lifts_and_natDegree_eq_and_monic
      (map_surjective jS.rangeRestrict.toRingHom jS.rangeRestrict_surjective q) hq
    have hz : j.IsIntegralElem z := by
      refine ⟨q', hqm, ?_⟩
      rw [← hqz, ← hq', eval₂_map]
      rfl
    obtain ⟨a, s, hs, hzs⟩ := h.exists_mul_eq_of_isIntegralElem hz p.asIdeal
    refine ⟨j a, hS₀ a, j s, hS₀ s, ?_, hzs⟩
    exact (((w.comap (σ : F →+* F)).valuation_le_one_iff _).mpr (hSw s)).antisymm
      (not_lt.mp ((hpw s).not.mpr hs))
  · intro u hSu hGu hu1 hu2
    have hgu (s : S') : g s ∈ u := by
      have h1 : Algebra.adjoin O (g '' G) ≤ ({ u.toSubring with
          algebraMap_mem' := fun o => by
            change algebraMap K F o ∈ u
            rw [← h.apply_algebraMap]
            exact hSu _ (hS₀ _) } : Subalgebra O F) := Algebra.adjoin_le hGu
      exact h1 (hadj s)
    -- `u` lies over `O`, and its centre is the closed point `ι p`
    have huO : u.comap (algebraMap K F) = O := by
      refine comap_eq_of_dominates (fun o => ?_) fun o ho => ?_
      · rw [← h.apply_algebraMap]
        exact hSu _ (hS₀ _)
      · rw [← h.apply_algebraMap]
        exact hu1 _ (hS₀ _) ((hpw _).mpr (hpO1 o ho))
    have hup (s : S) : u.valuation (j s) < 1 ↔ s ∈ p.asIdeal := by
      obtain ⟨r, hr⟩ := Chart.exists_prime (j := j) fun s => hSu _ (hS₀ s)
      have h1 : p.asIdeal = r.asIdeal := hpm.eq_of_le r.2.ne_top fun s hs =>
        (hr s).mp (hu1 _ (hS₀ s) ((hpw s).mpr hs))
      rw [hr, h1]
    -- the valuation ring `u'` with `u = σ⁻¹(u')`
    let u' := u.comap (σ.symm : F →+* F)
    have huu' : u'.comap (σ : F →+* F) = u := by
      ext z
      change σ.symm (σ z) ∈ u ↔ _
      rw [σ.symm_apply_apply]
    have hu'O : u'.comap (algebraMap K F) = O := by
      ext a
      change σ.symm (algebraMap K F a) ∈ u ↔ _
      rw [hτ', ← ValuationSubring.mem_comap, huO, hO']
    have hS'u' (s : S') : j' s ∈ u' := hgu s
    obtain ⟨r, hr⟩ := Chart.exists_prime (j := j') hS'u'
    have hr' (s : S') : s ∈ r.asIdeal ↔ u.valuation (g s) < 1 := by
      rw [← hr, NodeMiddle.valuation_comap_lt_one_iff]
      rfl
    have hrp : r.asIdeal ≤ p'.asIdeal := fun s hs => (hwg s).mp (hu2 _ (hadj s) ((hr' s).mp hs))
    obtain ⟨l', hl'⟩ := 𝒳.exists_centre η hu'O
    obtain ⟨l, hl⟩ := 𝒳.exists_centre η huO
    have hl'r := h'.centre_eq hu'O hS'u' hr hl'
    have hlp := h.centre_eq huO (fun s => hSu _ (hS₀ s)) hup hl
    have hrp' : r = p' := by
      by_contra hne
      have hrO : 𝒳.sch.hom.base (ι' r) = closedPoint O := by
        rw [h'.base_eq_iff]
        intro o ho
        rw [hr', hgO]
        change u.valuation (algebraMap K F (t.symm o)) < 1
        rw [← h.apply_algebraMap, hup]
        exact hpO1 _ ((map_mem_nonunits_iff t.symm o).mpr ho)
      have h1 : 𝒳.IsComponentPoint (ι' r) := by
        rw [𝒳.isComponentPoint_iff_not_isClosed _ hrO]
        intro hcl
        have h2 : ι' p' ∈ ({ι' r} : Set 𝒳.sch.left) :=
          ((h'.specializes_iff.mpr hrp).mem_closed hcl rfl)
        exact hne (ι'.isOpenEmbedding.injective h2).symm
      rw [← hl'r] at h1
      obtain ⟨ξ, hξ⟩ := hcomp u' ⟨_, 𝒳.isComponentValuation_of_centre η hη hl' h1⟩
      rw [huu'] at hξ
      have h2 := hξ.centre_eq huO hl
      have h3 : 𝒳.IsComponentPoint (ι p) := by
        rw [← hlp, h2]
        exact hξ.1
      exact (𝒳.isComponentPoint_iff_not_isClosed _ hpO).mp h3 hp
    intro z hz hzw
    obtain ⟨s, rfl⟩ := hadj' z hz
    rw [← hr', hrp']
    exact (hwg s).mp hzw

end SectionConjecture.SmoothProjCurve.NormalModel
