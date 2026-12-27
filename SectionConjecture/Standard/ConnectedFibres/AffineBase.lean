import SectionConjecture.Standard.ConnectedFibres.NoetherianBase
import SectionConjecture.Standard.ConnectedFibres.Proper
import SectionConjecture.Standard.ConnectedFibres.ReducedDescent

/-!
# Geometrically connected fibres of proper flat families

Let `f : X ⟶ S` be proper, flat, of finite presentation and geometrically reduced. We prove that
the property of a point of `S` to have a geometrically connected fibre is locally constant
(`isLocallyConstant_geometricallyConnected_fiber`): over an affine base, `f` has a proper flat
Noetherian model, whose fibres have a locally constant `h⁰` near the image of `S`, and a fibre is
geometrically connected if and only if `h⁰ = 1`.
-/

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace SectionConjecture.Standard.ConnectedFibres

/-- Every morphism from the spectrum of an algebra to an affine scheme is of the form `specTo`. -/
theorem exists_specTo_eq {S : Scheme.{u}} [IsAffine S] {B : Type u} [CommRing B]
    (q : Spec (.of B) ⟶ S) :
    ∃ i : Algebra Γ(S, ⊤) B, @specTo S _ B _ i = q ∧
      ∀ x : PrimeSpectrum B, PrimeSpectrum.comap (algebraMap Γ(S, ⊤) B) x =
        S.isoSpec.hom (q x) := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (q ≫ S.isoSpec.hom)
  let i : Algebra Γ(S, ⊤) B := φ.hom.toAlgebra
  have h : Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) B)) = q ≫ S.isoSpec.hom := hφ
  refine ⟨i, ?_, fun x => ?_⟩
  · rw [specTo, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · change Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) B)) x = _
    rw [h]
    rfl

theorem isLocallyConstant_geometricallyConnected_fiber_spec {R : Type u} [CommRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    [GeometricallyReduced f] :
    IsLocallyConstant fun t : (Spec (.of R) : Scheme.{u}) =>
      GeometricallyConnected (f.fiberToSpecResidueField t) := by
  obtain ⟨D, _, _, φ, Y, g, a, _, _, ha⟩ := exists_noetherian_model f
  let S : Scheme.{u} := Spec (.of D)
  have hN : IsNoetherianRing Γ(S, ⊤) := isNoetherianRing_of_ringEquiv D
    (Scheme.ΓSpecIso (.of D)).symm.commRingCatIsoToRingEquiv
  let ψ : Spec (.of R) ⟶ S := Spec.map (CommRingCat.ofHom φ)
  obtain ⟨r, hr, hr'⟩ := exists_eventually_h0_eq (S := S) g
  let π : (Spec (.of R) : Scheme.{u}) → PrimeSpectrum Γ(S, ⊤) := fun t => S.isoSpec.hom (ψ t)
  have hπ : Continuous π := S.isoSpec.hom.continuous.comp ψ.continuous
  have key (t : (Spec (.of R) : Scheme.{u})) :
      (GeometricallyConnected (f.fiberToSpecResidueField t) ↔ r (π t) = 1) ∧
      GeometricallyReduced (pullback.snd g (specTo S (π t).asIdeal.ResidueField)) := by
    let L : Type u := (Spec (.of R) : Scheme.{u}).residueField t
    let q : Spec (.of L) ⟶ Spec (.of R) := (Spec (.of R)).fromSpecResidueField t
    obtain ⟨i, hi, hi'⟩ := exists_specTo_eq (q ≫ ψ)
    have h1 : IsPullback (f.fiberι t) (f.fiberToSpecResidueField t) f q :=
      IsPullback.of_hasPullback _ _
    have h2 := h1.flip.paste_vert ha.flip |>.flip
    rw [← hi] at h2
    have hp : (⟨RingHom.ker (algebraMap Γ(S, ⊤) L), RingHom.ker_isPrime _⟩ :
        PrimeSpectrum Γ(S, ⊤)) = π t := by
      have h3 := hi' ⟨⊥, Ideal.isPrime_bot⟩
      have h4 : (q ≫ ψ) ⟨⊥, Ideal.isPrime_bot⟩ = ψ t :=
        congrArg ψ ((Spec (.of R)).fromSpecResidueField_apply t _)
      exact h3.trans (congrArg S.isoSpec.hom h4)
    have h4 : GeometricallyReduced (f.fiberToSpecResidueField t) := inferInstance
    let f' : f.fiber t ⟶ Spec (.of L) := f.fiberToSpecResidueField t
    have : IsProper f' := inferInstanceAs (IsProper (pullback.snd _ _))
    have : GeometricallyReduced f' := h4
    refine ⟨?_, ?_⟩
    · rw [← hp, ← hr' L _ _ f' h2]
      exact geometricallyConnected_iff_h0_eq_one f'
    · have hker : (π t).asIdeal = RingHom.ker (algebraMap Γ(S, ⊤) L) :=
        congrArg PrimeSpectrum.asIdeal hp.symm
      let j : (π t).asIdeal.ResidueField →+* L :=
        Ideal.ResidueField.lift (π t).asIdeal (algebraMap Γ(S, ⊤) L) hker.le
          fun x hx => IsUnit.mk0 _ fun h => hx (hker ▸ h)
      obtain ⟨b, hb⟩ := exists_isPullback j (fun r => Ideal.ResidueField.lift_algebraMap ..)
        (IsPullback.of_hasPullback g (specTo S (π t).asIdeal.ResidueField)) h2
      exact geometricallyReduced_of_isPullback j hb
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun t => ?_
  filter_upwards [hπ.continuousAt.eventually (hr (π t) (key t).2)] with t' ht'
  rw [(key t').1, (key t).1, ht']

/-- Geometric connectedness of fibres is insensitive to base change. -/
theorem geometricallyConnected_fiber_iff {X Y S T : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ T} {a : Y ⟶ X}
    {j : T ⟶ S} (h : IsPullback a g f j) [IsProper f] [GeometricallyReduced f] [IsProper g]
    [GeometricallyReduced g] (t : T) :
    GeometricallyConnected (g.fiberToSpecResidueField t) ↔
      GeometricallyConnected (f.fiberToSpecResidueField (j t)) := by
  let K : Type u := S.residueField (j t)
  let L : Type u := T.residueField t
  let f' : f.fiber (j t) ⟶ Spec (.of K) := f.fiberToSpecResidueField (j t)
  let g' : g.fiber t ⟶ Spec (.of L) := g.fiberToSpecResidueField t
  have : IsProper f' := inferInstanceAs (IsProper (pullback.snd _ _))
  have : IsProper g' := inferInstanceAs (IsProper (pullback.snd _ _))
  have : GeometricallyReduced f' :=
    inferInstanceAs (GeometricallyReduced (f.fiberToSpecResidueField (j t)))
  have : GeometricallyReduced g' :=
    inferInstanceAs (GeometricallyReduced (g.fiberToSpecResidueField t))
  let : Algebra K L := (j.residueFieldMap t).hom.toAlgebra
  have h1 : h0 g' = h0 f' :=
    h0_eq_of_isPullback f' L _ g' (isPullback_fiberToSpecResidueField_of_isPullback h t)
  exact (geometricallyConnected_iff_h0_eq_one g').trans
    (h1 ▸ (geometricallyConnected_iff_h0_eq_one f').symm)

/-- **Geometric connectedness of the fibres is locally constant** for proper, flat and geometrically
reduced morphisms of finite presentation. -/
theorem isLocallyConstant_geometricallyConnected_fiber {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    [Flat f] [LocallyOfFinitePresentation f] [GeometricallyReduced f] :
    IsLocallyConstant fun t : S => GeometricallyConnected (f.fiberToSpecResidueField t) := by
  refine (IsLocallyConstant.iff_exists_open _).mpr fun t => ?_
  obtain ⟨R, j, hj, ⟨x, hx⟩, -⟩ := AlgebraicGeometry.Scheme.exists_affine_mem_range_and_range_subset
    (X := S) (x := t) (U := ⊤) trivial
  have : IsProper (pullback.snd f j) := inferInstance
  have h1 := isLocallyConstant_geometricallyConnected_fiber_spec (R := R) (pullback.snd f j)
  obtain ⟨U, hU, hxU, hUx⟩ := (IsLocallyConstant.iff_exists_open _).mp h1 x
  have key := geometricallyConnected_fiber_iff (IsPullback.of_hasPullback f j)
  refine ⟨j '' U, j.isOpenEmbedding.isOpenMap _ hU, ⟨x, hxU, hx⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  subst hx
  exact (propext (key y)).symm.trans ((hUx y hy).trans (propext (key x)))

end SectionConjecture.Standard.ConnectedFibres
