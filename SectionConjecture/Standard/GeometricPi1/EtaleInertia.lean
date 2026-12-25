import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# Inertia acts trivially on finite étale covers

Let `Y → X` be a finite étale morphism of proper schemes over a field `k`, let `N` be a field over
`k` and `V ⊇ k` a valuation ring of `N`. An automorphism `g` of `N` that stabilizes `V` and acts
trivially on its residue field fixes every point `Spec N → Y` whose image in `X` it fixes
(`specMap_comp_eq_of_inertia`): both points extend to `Spec V`, the extensions agree over `X` and
at the closed point, and `Y → X` is unramified.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace SectionConjecture.Standard.GeometricPi1

universe u

/-- Two morphisms from a local scheme to an unramified `X`-scheme that agree at the closed point
and over `X` are equal. -/
theorem ext_of_formallyUnramified {X Y : Scheme.{u}} (f : Y ⟶ X) [FormallyUnramified f]
    [LocallyOfFiniteType f] {R κ : CommRingCat.{u}} [IsLocalRing R] [Nontrivial κ] (π : R ⟶ κ)
    (hπ : ∀ x : Spec κ, Spec.map π x = IsLocalRing.closedPoint R)
    (a b : Spec R ⟶ Y) (hf : a ≫ f = b ≫ f) (h : Spec.map π ≫ a = Spec.map π ≫ b) : a = b := by
  let c : Spec R ⟶ pullback f f := pullback.lift a b hf
  have hc : Spec.map π ≫ c = (Spec.map π ≫ a) ≫ pullback.diagonal f := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]; simp
    · rw [Category.assoc, pullback.lift_snd, ← h]; simp
  have hle : Set.range c ⊆ Set.range (pullback.diagonal f) := by
    obtain ⟨x⟩ : Nonempty (Spec κ) := inferInstance
    let U : (Spec R).Opens := c ⁻¹ᵁ (pullback.diagonal f).opensRange
    have hU : IsLocalRing.closedPoint R ∈ U := by
      refine ⟨(Spec.map π ≫ a) x, ?_⟩
      rw [← hπ x, ← Scheme.Hom.comp_apply, ← hc, Scheme.Hom.comp_apply]
    have hU' : U = ⊤ := (IsLocalRing.closedPoint_mem_iff U).mp hU
    rintro _ ⟨y, rfl⟩
    have : y ∈ U := hU' ▸ trivial
    exact this
  let l := IsOpenImmersion.lift (pullback.diagonal f) c hle
  have hl : l ≫ pullback.diagonal f = c := IsOpenImmersion.lift_fac _ _ _
  have ha : a = l := by
    rw [← pullback.lift_fst a b hf, ← show c = pullback.lift a b hf from rfl, ← hl]
    simp
  have hb : b = l := by
    rw [← pullback.lift_snd a b hf, ← show c = pullback.lift a b hf from rfl, ← hl]
    simp
  rw [ha, hb]

/-- **Inertia acts trivially on étale covers.** -/
theorem specMap_comp_eq_of_inertia {k N : Type u} [Field k] [Field N] [Algebra k N]
    {X Y : Scheme.{u}} (f : Y ⟶ X) [FormallyUnramified f] [LocallyOfFiniteType f]
    (πX : X ⟶ Spec (.of k)) [IsSeparated πX] [IsProper (f ≫ πX)]
    (y : Spec (.of N) ⟶ Y)
    (hy : y ≫ f ≫ πX = Spec.map (CommRingCat.ofHom (algebraMap k N)))
    (V : ValuationSubring N) (hV : ∀ c : k, algebraMap k N c ∈ V) (g : N →+* N)
    (hgk : ∀ c : k, g (algebraMap k N c) = algebraMap k N c)
    (hgV : ∀ x ∈ V, g x ∈ V) (hg : ∀ x ∈ V, g x - x ∈ V.nonunits)
    (hgX : Spec.map (CommRingCat.ofHom g) ≫ y ≫ f = y ≫ f) :
    Spec.map (CommRingCat.ofHom g) ≫ y = y := by
  let i : V →+* N := algebraMap V N
  let c : k →+* V := (algebraMap k N).codRestrict V hV
  let γ : V →+* V := (g.comp i).codRestrict V fun x ↦ hgV x x.2
  have hdom : IsDominant (Spec.map (CommRingCat.ofHom i)) := by
    refine ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical i).mpr ?_⟩
    rw [(RingHom.injective_iff_ker_eq_bot i).mp (IsFractionRing.injective V N)]
    exact bot_le
  have hsq : CommSq y (Spec.map (CommRingCat.ofHom i)) (f ≫ πX)
      (Spec.map (CommRingCat.ofHom c)) := by
    refine ⟨?_⟩
    rw [hy, ← Spec.map_comp]
    rfl
  have hex : ValuativeCriterion.Existence (f ≫ πX) := by
    have : UniversallyClosed (f ≫ πX) := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at this
    exact this.1
  obtain ⟨l, hl, hl'⟩ : ∃ l : Spec (.of V) ⟶ Y, Spec.map (CommRingCat.ofHom i) ≫ l = y ∧
      l ≫ f ≫ πX = Spec.map (CommRingCat.ofHom c) := by
    obtain ⟨⟨l, hl, hl'⟩⟩ := (hex ⟨V, N, y, _, hsq⟩).exists_lift
    exact ⟨l, hl, hl'⟩
  have hγi : Spec.map (CommRingCat.ofHom i) ≫ Spec.map (CommRingCat.ofHom γ) =
      Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom i) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    rfl
  have hcγ : Spec.map (CommRingCat.ofHom γ) ≫ l ≫ f = l ≫ f := by
    have : IsReduced (Spec (.of V)) := inferInstance
    refine ext_of_isDominant_of_isSeparated πX ?_ (Spec.map (CommRingCat.ofHom i)) ?_
    · rw [Category.assoc, Category.assoc, hl', ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      exact RingHom.ext fun x ↦ Subtype.ext (hgk x)
    · rw [reassoc_of% hγi, reassoc_of% hl, hgX]
  have hκ : Spec.map (CommRingCat.ofHom (IsLocalRing.residue V)) ≫
      Spec.map (CommRingCat.ofHom γ) =
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue V)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext x
    refine sub_eq_zero.mp ?_
    rw [RingHom.comp_apply, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      ← ValuationSubring.coe_mem_nonunits_iff]
    exact hg x x.2
  have hll : Spec.map (CommRingCat.ofHom γ) ≫ l = l := by
    have : IsLocalRing (CommRingCat.of V) := inferInstanceAs (IsLocalRing V)
    have : Nontrivial (CommRingCat.of (IsLocalRing.ResidueField V)) :=
      inferInstanceAs (Nontrivial (IsLocalRing.ResidueField V))
    refine ext_of_formallyUnramified f (CommRingCat.ofHom (IsLocalRing.residue V)) (fun x ↦ ?_)
      _ _ (by rw [Category.assoc, hcγ]) (by rw [reassoc_of% hκ])
    refine PrimeSpectrum.ext ?_
    have hx : x.asIdeal = ⊥ := by
      have := x.2.ne_top
      exact (Ideal.eq_bot_or_top (K := IsLocalRing.ResidueField V) x.asIdeal).resolve_right this
    change Ideal.comap (IsLocalRing.residue V) x.asIdeal = IsLocalRing.maximalIdeal V
    rw [hx]
    exact IsLocalRing.ker_residue
  rw [← hl, ← reassoc_of% hγi, hll]

end SectionConjecture.Standard.GeometricPi1
