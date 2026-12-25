import SectionConjecture.PartI.MetroTower
import SectionConjecture.PartI.MarkedGraphs
import SectionConjecture.Foundations.PlacePoints

/-!
# Marked places lift through the tower (draft §5, splitglobal.tex l.15–20)

Theorem 5.1 (`metrotower`) asks, at every finite place `w` outside `S₀`, for a point
`z ∈ X(K_w)` that lifts to `C_n(K_w)` for every `n` (`hloc`). In the draft this is the local
hypothesis: "`s_p` is the pro-`p` abelian section of a local point". In Part I the local points
are the marks (`MarkedPlace`, from `HasMarkedPlaces.nonempty_markedPlace`), which exist at every
finite place, so `S₀ = ∅`. Here we state that a mark at `w` gives such a `z`, also for a mark of a
section that agrees with `f` modulo the closure of `⁅Δ, Δ⁆`. The proof of #595
(`exists_omissionLevels_of_nondegenerate`) uses it for the section descended to `E`.
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory IsDedekindDomain NumberField

variable {K F : Type} [Field K] [Field F] [Algebra K F]

attribute [local instance] MarkedPlace.alg MarkedPlace.tower

/-- **The point of a mark on a proper scheme** (splitglobal.tex l.15–20). Let `E` be a field over
`K` with a `K`-embedding `i : E → Ω` whose image is fixed by every lift to `Gal(Ω/F)` of a value of
`f`, and `η` a point over `E` of a proper scheme `Y` over `K`. Then `Y` has a point `z` over the
completion `K_v` which, over `K̄_v`, is the value map `r` of `Z` composed with any lift
`l : Spec W → Y` of `η ∘ i`.

Proof: by equivariance the values of `r` on `W ∩ E` are fixed by `G_{K_v}`, so they lie in `K_v`
(`exists_algHom_comp_eq_of_forall_fixed`). Then `z` is the valuative lift of `η` over `W ∩ E`
(`exists_valuativeLift`) at this `K_v`-valued map. Over `W` this lift agrees with `l`
(`eq_of_specMap_comp_eq`). -/
theorem MarkedPlace.exists_localPoint [NumberField K] {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F}
    {f : GK K F → Pi1 K F} {v : SAV.Place K} (Z : MarkedPlace φ f v) {E : Type} [Field E]
    [Algebra K E] (i : E →ₐ[K] Ω F)
    (hi : ∀ y (σ : Gal(Ω F / F)), (σ : Pi1 K F) = f y → ∀ e, σ (i e) = i e)
    {Y : Over (Spec (.of K))} [IsProper Y.hom] (η : SAV.spec K E ⟶ Y) :
    ∃ z : SAV.spec K v.Completion ⟶ Y, ∀ l : SAV.spec K Z.W ⟶ Y,
      SAV.specMap (IsScalarTower.toAlgHom K Z.W (Ω F)) ≫ l = SAV.specMap i ≫ η →
      SAV.specMap (IsScalarTower.toAlgHom K v.Completion (AlgebraicClosure v.Completion)) ≫ z =
        SAV.specMap Z.r ≫ l := by
  -- The valuation ring `W ∩ E` of `E`, and the restriction `W ∩ E → W` of `i`.
  let V : ValuationSubring E := Z.W.comap (i : E →+* Ω F)
  have hK (k : K) : algebraMap K E k ∈ V := by
    change i (algebraMap K E k) ∈ Z.W
    rw [i.commutes, IsScalarTower.algebraMap_apply K Z.W (Ω F)]
    exact (algebraMap K Z.W k).2
  let : Algebra K V := ((algebraMap K E).codRestrict V hK).toAlgebra
  have : IsScalarTower K V E := .of_algebraMap_eq fun _ => rfl
  let res : V →ₐ[K] Z.W :=
    { toFun := fun a => ⟨i a, a.2⟩
      map_one' := Subtype.ext (map_one i)
      map_mul' := fun a b => Subtype.ext (map_mul i (a : E) b)
      map_zero' := Subtype.ext (map_zero i)
      map_add' := fun a b => Subtype.ext (map_add i (a : E) b)
      commutes' := fun k => Subtype.ext ((i.commutes k).trans
        (IsScalarTower.algebraMap_apply K Z.W (Ω F) k)) }
  -- On `W ∩ E` the values of `r` are fixed by `G_{K_v}`, so they lie in `K_v`.
  have hfix (a : V) (g : SAV.GK v.Completion) : g (Z.r (res a)) = Z.r (res a) := by
    obtain ⟨τ, hτ, hr⟩ := Z.equivariant g
    rw [← hr]
    exact congrArg Z.r (Subtype.ext (hi _ τ.val hτ a))
  obtain ⟨ψ, hψ⟩ := exists_algHom_comp_eq_of_forall_fixed (Z.r.comp res) hfix
  obtain ⟨l₀, hl₀⟩ := exists_valuativeLift V η
  refine ⟨SAV.specMap ψ ≫ l₀, fun l hl => ?_⟩
  have hres : SAV.specMap res ≫ l₀ = l := by
    refine eq_of_specMap_comp_eq (IsScalarTower.toAlgHom K Z.W (Ω F)) Subtype.val_injective ?_
    rw [hl, ← Category.assoc, ← SAV.specMap_comp,
      show (IsScalarTower.toAlgHom K Z.W (Ω F)).comp res =
        i.comp (IsScalarTower.toAlgHom K V E) from AlgHom.ext fun _ => rfl,
      SAV.specMap_comp, Category.assoc, hl₀]
  rw [← Category.assoc, ← SAV.specMap_comp, hψ, SAV.specMap_comp, Category.assoc, hres]

/-- **A mark lifts through the tower** (splitglobal.tex l.15–20). Let `Z` be a marked place at the
finite place `w` of a section `f'` that agrees with `f` modulo the closure of `⁅Δ, Δ⁆`. Then some
point `z ∈ X(K_w)` lifts to `C_n(K_w)` for every `n`. Allowing `f'` is what the descent of the marks
in Lemma 8.2 (`lem:graph`, cutjoint.tex l.153–163) provides, since only the geometrically abelian
section descends; for `f' = f` it is `hloc` for `HasMarkedPlaces`.

Proof sketch.
* Let `r : W → K̄_w` be the value map of `Z`. For `a ∈ W ∩ F` and `g ∈ G_{K_w}`, equivariance
  gives some `τ` in the decomposition group of `W` with `r(τ a) = g(r a)`. Since `τ` fixes `F`,
  `r(a)` is fixed by `G_{K_w}`, so it lies in `K_w`.
* Thus `r` restricted to `W ∩ F` is a `K_w`-valued place of `F` over `K` (possibly with trivial
  valuation). Since `X` is proper, it gives `z ∈ X(K_w)` by the valuative criterion.
* The same holds on `W ∩ F_n`, where `F_n = coverField f p n`. There, `τ` maps to a value of `f'`
  in `π₁(X)`, which is a value of `f` times an element of the closure of `⁅Δ, Δ⁆ ⊆ Δ_n`. So it lies
  in `coverSubgroup f p n`, and `τ` fixes `F_n`. This gives `z_n ∈ C_n(K_w)`.
* `π_n ∘ z_n = z`, because both come from the same place of `F` (uniqueness in the valuative
  criterion, with `π_n` the model map over `F ⊆ F_n`).

The completion `(SAV.Place.finite w).Completion` of `Z` is identified with
`w.adicCompletion K`. -/
theorem CoverTower.exists_lift_of_markedPlace [NumberField K] {f : GK K F → Pi1 K F} {p : ℕ}
    [Fact p.Prime] (𝒞 : CoverTower f p) {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F}
    {f' : GK K F → Pi1 K F}
    (hf' : ∀ g, f' g * (f g)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (w : HeightOneSpectrum (𝓞 K)) (Z : MarkedPlace φ f' (SAV.Place.finite w)) :
    ∃ z : SAV.spec K (w.adicCompletion K) ⟶ 𝒞.X.toOver, ∀ n,
      ∃ z' : SAV.spec K (w.adicCompletion K) ⟶ (𝒞.C n).toOver, z' ≫ 𝒞.π n = z := by
  show ∃ z : SAV.spec K (SAV.Place.finite w).Completion ⟶ 𝒞.X.toOver, ∀ n,
    ∃ z' : SAV.spec K (SAV.Place.finite w).Completion ⟶ (𝒞.C n).toOver, z' ≫ 𝒞.π n = z
  -- The values of `f'` lie in `coverSubgroup f p n`, so their lifts fix `F_n`.
  have hcov (n : ℕ) (y : GK K F) : f' y ∈ coverSubgroup f p n := by
    simpa using (coverSubgroup f p n).mul_mem (abelianLevel_le_coverSubgroup f p n
      (closure_commutator_le_abelianLevel p n (hf' y))) (mem_coverSubgroup f p n y)
  let iF := IsScalarTower.toAlgHom K F (Ω F)
  obtain ⟨z, hz⟩ := Z.exists_localPoint iF (fun _ σ _ e => σ.commutes e) 𝒞.ηX
  obtain ⟨lX, hlX⟩ := exists_valuativeLift Z.W (SAV.specMap iF ≫ 𝒞.ηX)
  refine ⟨z, fun n => ?_⟩
  let iC := (coverField f p n).val.restrictScalars K
  have hiC (y : GK K F) (σ : Gal(Ω F / F)) (hσ : (σ : Pi1 K F) = f' y)
      (e : coverField f p n) : σ (iC e) = iC e := by
    have he : (e : Ω F) ∈ IntermediateField.fixedField
        ((coverSubgroup f p n).comap (QuotientGroup.mk' (inertiaKernel K F))) := e.2
    refine (IntermediateField.mem_fixedField_iff _ _).mp he σ ?_
    change (σ : Pi1 K F) ∈ coverSubgroup f p n
    exact hσ ▸ hcov n y
  obtain ⟨z', hz'⟩ := Z.exists_localPoint iC hiC (𝒞.ηC n)
  obtain ⟨lC, hlC⟩ := exists_valuativeLift Z.W (SAV.specMap iC ≫ 𝒞.ηC n)
  refine ⟨z', ?_⟩
  -- Over `W` both points come from the lift of the generic point of `X`.
  have hl : lC ≫ 𝒞.π n = lX := by
    refine eq_of_specMap_comp_eq (IsScalarTower.toAlgHom K Z.W (Ω F)) Subtype.val_injective ?_
    rw [hlX, ← Category.assoc, hlC, Category.assoc, 𝒞.ηC_π, ← Category.assoc,
      ← SAV.specMap_comp,
      show iC.comp (IsScalarTower.toAlgHom K F (coverField f p n)) = iF from
        AlgHom.ext fun _ => rfl]
  refine SAV.spec_injective (IsScalarTower.toAlgHom K (SAV.Place.finite w).Completion
    (AlgebraicClosure (SAV.Place.finite w).Completion)) ?_
  dsimp only
  rw [← Category.assoc, hz' lC hlC, Category.assoc, hl, hz lX hlX]

end SectionConjecture

end
