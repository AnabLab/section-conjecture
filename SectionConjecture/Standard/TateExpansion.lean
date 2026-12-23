import SectionConjecture.Standard.KummerEnd

/-!
# Restricting the étale commutant to the Tate module

Extend by zero on a stable complement, then restrict an expansion in
geometric pullbacks to the dual Tate module and dualize.
-/

namespace SectionConjecture.Standard

/-- Extend a commuting endomorphism by zero on a stable complement. -/
theorem exists_commuting_extension {k V W Γ : Type*} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : Γ → Module.End k V) (σ : Γ → Module.End k W)
    (j : V →ₗ[k] W) (hj : Function.Injective j) (he : ∀ g x, j (ρ g x) = σ g (j x))
    (h : ∀ S : Submodule k W, (∀ g x, x ∈ S → σ g x ∈ S) →
      ∃ T : Submodule k W, IsCompl S T ∧ ∀ g x, x ∈ T → σ g x ∈ T)
    (X : Module.End k V) (hX : ∀ g, ρ g * X = X * ρ g) :
    ∃ X' : Module.End k W, (∀ g, σ g * X' = X' * σ g) ∧ ∀ v, X' (j v) = j (X v) := by
  obtain ⟨T, hc, hT⟩ := h (LinearMap.range j) (by
    rintro g _ ⟨v, rfl⟩
    exact ⟨ρ g v, he g v⟩)
  obtain ⟨q, hq, hqT⟩ : ∃ q : W →ₗ[k] V, (∀ v, q (j v) = v) ∧ ∀ t ∈ T, q t = 0 := by
    let E := LinearEquiv.ofInjective j hj
    refine ⟨E.symm.toLinearMap ∘ₗ Submodule.projectionOnto _ T hc,
      fun v ↦ ?_, fun t ht ↦ ?_⟩
    · change E.symm (Submodule.projectionOnto _ T hc (E v : W)) = v
      rw [Submodule.projectionOnto_apply_left, E.symm_apply_apply]
    · change E.symm (Submodule.projectionOnto _ T hc t) = 0
      rw [Submodule.projectionOnto_apply_of_mem_right hc ht, map_zero]
  have hqσ (g : Γ) (w : W) : q (σ g w) = ρ g (q w) := by
    obtain ⟨_, ⟨v, rfl⟩, t, ht, rfl⟩ := Submodule.mem_sup.mp
      (show w ∈ LinearMap.range j ⊔ T by rw [hc.sup_eq_top]; trivial)
    simp only [map_add, ← he, hq, hqT t ht, hqT _ (hT g t ht), add_zero]
  refine ⟨j ∘ₗ X ∘ₗ q, fun g ↦ LinearMap.ext fun w ↦ ?_,
    fun v ↦ congrArg (fun z ↦ j (X z)) (hq v)⟩
  change σ g (j (X (q w))) = j (X (q (σ g w)))
  rw [hqσ, ← he]
  exact congrArg j (LinearMap.congr_fun (hX g) (q w))

/-- If the dual representation embeds equivariantly, a linear combination of operators
on the ambient space restricting to the dual of an endomorphism gives the corresponding
linear combination on the original space. -/
theorem mem_span_of_dual_intertwines {k V W ι : Type*} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (j : Module.Dual k V →ₗ[k] W) (hj : Function.Injective j)
    (r : ι → Module.End k V) (R : ι → Module.End k W)
    (h : ∀ i v, j ((r i).dualMap v) = R i (j v)) {X : Module.End k V} {Y : Module.End k W}
    (hY : ∀ v, Y (j v) = j (X.dualMap v)) (hX : Y ∈ Submodule.span k (Set.range R)) :
    X ∈ Submodule.span k (Set.range r) := by
  obtain ⟨Z, hz, he⟩ : ∃ Z ∈ Submodule.span k (Set.range r),
      ∀ v, j (Z.dualMap v) = Y (j v) := by
    clear hY
    induction hX using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact ⟨r i, Submodule.subset_span (Set.mem_range_self i), h i⟩
    | zero => exact ⟨0, Submodule.zero_mem _, fun v ↦ by
        rw [show (0 : Module.End k V).dualMap v = 0 by ext; simp, map_zero]
        rfl⟩
    | add _ _ _ _ hi hk =>
      obtain ⟨U, hu, he⟩ := hi
      obtain ⟨Z, hz, hf⟩ := hk
      refine ⟨U + Z, Submodule.add_mem _ hu hz, fun v ↦ ?_⟩
      have hv : (U + Z).dualMap v = U.dualMap v + Z.dualMap v := by ext; simp
      rw [hv, map_add, he, hf]
      rfl
    | smul a _ _ hi =>
      obtain ⟨U, hu, he⟩ := hi
      refine ⟨a • U, Submodule.smul_mem _ a hu, fun v ↦ ?_⟩
      have hv : (a • U).dualMap v = a • U.dualMap v := by ext; simp
      rw [hv, map_smul, he]
      rfl
  have heq : Z = X := by
    refine LinearMap.ext fun v ↦ sub_eq_zero.mp ?_
    refine (Module.forall_dual_apply_eq_zero_iff k _).mp fun χ ↦ ?_
    rw [map_sub]
    exact sub_eq_zero.mpr (LinearMap.congr_fun (hj ((he χ).trans (hY χ))) v)
  exact heq ▸ hz

end SectionConjecture.Standard
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence
open SectionConjecture.LogBound.Vertical (model)
open SectionConjecture.LogBound.FixedField

namespace SectionConjecture.Standard

/-- Extend the dual of an endomorphism by zero on a stable complement in cohomology.
A geometric expansion on cohomology then restricts to the required expansion on
the rational Tate module (Proposition 11.1, `eq:matrix`). -/
theorem geometric_span_of_cohomology_span (het : DegreeOneSemisimplicity)
    {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (A : SAV.AbVar F) {G : AGp (Sp L)} (a : AGp.Cart (Sp.map (algebraMap F L)) G (model A))
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (g : Gal(L/F) → (G.alg.X ⟶ G.alg.X))
    (hg : ∀ τ, g τ ≫ G.alg.π = G.alg.π ≫ Sp.map (τ : Gal(L/F)).toRingHom)
    (hgf : ∀ τ, g τ ≫ a.alg.hom = a.alg.hom)
    (h : let U := fun τ ↦ (Cell.Along.single _ (g τ) (hg τ)).pullET ℓ 1
      ∀ Y : Module.End ℚ_[ℓ] ((Cell.single G.alg).ET ℓ 1),
        (∀ τ, U τ * Y = Y * U τ) →
          Y ∈ Submodule.span ℚ_[ℓ] (Set.range (cohomologyEnd (G := G) ℓ)))
    (X : Module.End ℚ_[ℓ] (V A L ℓ))
    (hX : ∀ τ : Gal(L/F), linear A L ℓ (A.map τ.toAlgHom) * X =
      X * linear A L ℓ (A.map τ.toAlgHom)) :
    X ∈ Submodule.span ℚ_[ℓ] (Set.range fun f : G.End ↦ linear A L ℓ (geometricEnd A a f)) := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  obtain ⟨i, hi, hgal, hend⟩ := exists_equivariant_tate_cohomology_embedding A a ℓ g hg hgf
  let D (τ : Gal(L/F)) := (linear A L ℓ (A.map τ.symm.toAlgHom)).dualMap
  let U (τ : Gal(L/F)) := (Cell.Along.single _ (g τ) (hg τ)).pullET ℓ 1
  have hD (τ : Gal(L/F)) : D τ * X.dualMap = X.dualMap * D τ := by
    refine LinearMap.ext fun χ ↦ LinearMap.ext fun v ↦ ?_
    exact congrArg χ (LinearMap.congr_fun (hX τ.symm).symm v)
  obtain ⟨γ, hγ, hγf, hstable⟩ := het (model A).alg
    (LogBound.Vertical.model_abVar A).toGood.smooth (LogBound.Vertical.model_abVar A).projective
      L G.alg a.alg.hom a.alg.pb ⟨ℓ, hℓ.out⟩
  have he : γ = g := by
    funext τ
    exact a.alg.pb.hom_ext ((hγf τ).trans (hgf τ).symm) ((hγ τ).trans (hg τ).symm)
  subst γ
  obtain ⟨Y, hY, hji⟩ := exists_commuting_extension D U i hi hgal hstable X.dualMap hD
  exact mem_span_of_dual_intertwines i hi (fun f ↦ linear A L ℓ (geometricEnd A a f))
    (cohomologyEnd (G := G) ℓ) hend hji (h Y hY)

end SectionConjecture.Standard
