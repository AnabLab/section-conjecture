import SectionConjecture.PartI.GeomKernelFinite
import SectionConjecture.Standard.KernelH1Rep
import SectionConjecture.Standard.PermutationModule

/-!
# Continuous homomorphisms from the pro-`p` surface group to `ℚ_p`

For the trivial representation `ℚ_p` of `SurfaceProP p g`, the continuous one-cocycles are the
continuous homomorphisms to `ℚ_p`, and evaluation at the `2g` generators identifies them with
`ℚ_p^{2g}` (`SurfaceH1Rat.contZ1EquivFun`):
* a continuous homomorphism is determined by its values on the topological generators;
* every tuple in `ℤ_p^{2g}` is the tuple of values of a homomorphism to `ℤ_p ⊆ ℚ_p`, since
  `ℤ_p` is pro-`p` and the relator, a product of commutators, dies in a commutative group
  (`SurfaceH1Rat.exists_contZ1_apply_of`). These tuples span `ℚ_p^{2g}`.

With `cocycleClass`, which is bijective for trivial actions, this gives
`H¹(SurfaceProP p g, ℚ_p) ≅ ℚ_p^{2g}` (`SurfaceH1Rat.continuousCohomologyOneEquivFun`).
-/

noncomputable section

namespace SectionConjecture.Standard.SurfaceH1Rat

open TauCeti

variable (p g : ℕ) [Fact p.Prime]

/-- The trivial representation `ℚ_p` of the pro-`p` surface group. -/
abbrev triv : TopRep ℚ_[p] (SurfaceProP p g) :=
  trivialRep ℚ_[p] ℚ_[p] (SurfaceProP p g)

/-- The generator `xᵢ` of the pro-`p` surface group. -/
abbrev gen (i : Fin (2 * g)) : SurfaceProP p g :=
  presentedProP.of p _ i

variable {p g}

/-- The action on `triv p g` is trivial. -/
theorem triv_apply (s : SurfaceProP p g) (x : (triv p g).V) : (triv p g).ρ s x = x :=
  rfl

/-- The action map of `triv p g` is jointly continuous. -/
theorem continuous_triv : Continuous fun q : SurfaceProP p g × (triv p g).V ↦
    (triv p g).ρ q.1 q.2 :=
  continuous_snd

/-- **Evaluation at the generators**, `c ↦ (c (xᵢ))ᵢ`. -/
def evalGen : contZ1 (triv p g) →ₗ[ℚ_[p]] (Fin (2 * g) → ℚ_[p]) where
  toFun c i := (c : SurfaceProP p g → ℚ_[p]) (gen p g i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A continuous one-cocycle for the trivial action vanishing on the generators is zero. -/
theorem evalGen_injective : Function.Injective (evalGen (p := p) (g := g)) := by
  refine (injective_iff_map_eq_zero _).mpr fun c hc ↦ ?_
  have hc' := (mem_contZ1_iff_of_trivial triv_apply).mp c.2
  let φ : SurfaceProP p g →* Multiplicative ℚ_[p] :=
    { toFun := fun s ↦ Multiplicative.ofAdd ((c : SurfaceProP p g → ℚ_[p]) s)
      map_one' := by
        have h := hc'.2 1 1
        simp only [mul_one, left_eq_add] at h
        rw [h]; rfl
      map_mul' := fun s t ↦ by rw [hc'.2 s t]; rfl }
  have hφ : φ = 1 := MonoidHom.eq_of_eqOn_of_topologicalClosure_closure_eq_top
    presentedProP.topologicalClosure_closure_range_of_eq_top
    (continuous_ofAdd.comp hc'.1) continuous_const fun s hs ↦ by
      obtain ⟨i, rfl⟩ := hs
      have := congrFun hc i
      change Multiplicative.ofAdd ((c : SurfaceProP p g → ℚ_[p]) (gen p g i)) = 1
      rw [show (c : SurfaceProP p g → ℚ_[p]) (gen p g i) = 0 from this]; rfl
  exact Subtype.ext (funext fun s ↦ congrArg Multiplicative.toAdd (DFunLike.congr_fun hφ s))

/-- Every tuple of `p`-adic integers is the tuple of values on the generators of a continuous
homomorphism `SurfaceProP p g → ℤ_p ⊆ ℚ_p`: `ℤ_p` is pro-`p`, and the relator, a product of
commutators, dies in the commutative group `ℤ_p`. -/
theorem exists_contZ1_apply_of (w : Fin (2 * g) → ℤ_[p]) :
    ∃ c : contZ1 (triv p g), evalGen c = fun i ↦ (w i : ℚ_[p]) := by
  let f₀ : freeProP p (Fin (2 * g)) →ₜ* Multiplicative ℤ_[p] :=
    freeProP.lift (isProP_multiplicative_padicInt p) fun i ↦ Multiplicative.ofAdd (w i)
  have hf₀ : ∀ r ∈ ({demushkinWordNeTwo 0 (2 * g) (freeProPGen p (2 * g))} :
      Set (freeProP p (Fin (2 * g)))), f₀ r = 1 := by
    rintro r rfl
    rw [map_demushkinWordNeTwo, demushkinWordNeTwo_eq_of_commGroup, pow_zero]
  let f : SurfaceProP p g →ₜ* Multiplicative ℤ_[p] := presentedProP.lift f₀ hf₀
  let c : SurfaceProP p g → ℚ_[p] := fun s ↦ ((Multiplicative.toAdd (f s) : ℤ_[p]) : ℚ_[p])
  have hc : c ∈ contZ1 (triv p g) := by
    refine (mem_contZ1_iff_of_trivial triv_apply).mpr ⟨?_, fun s t ↦ ?_⟩
    · exact continuous_subtype_val.comp (continuous_toAdd.comp (map_continuous f))
    · change ((Multiplicative.toAdd (f (s * t)) : ℤ_[p]) : ℚ_[p]) = _
      rw [map_mul, toAdd_mul, PadicInt.coe_add]
  refine ⟨⟨c, hc⟩, funext fun i ↦ ?_⟩
  change ((Multiplicative.toAdd (f (gen p g i)) : ℤ_[p]) : ℚ_[p]) = _
  rw [presentedProP.lift_of, freeProP.lift_of, toAdd_ofAdd]

/-- Every tuple in `ℚ_p^{2g}` is the tuple of values on the generators of a continuous
one-cocycle: the tuples in `ℤ_p^{2g}` are, and they span. -/
theorem evalGen_surjective : Function.Surjective (evalGen (p := p) (g := g)) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun ℚ_[p] (Fin (2 * g))).span_eq,
    Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  obtain ⟨c, hc⟩ := exists_contZ1_apply_of (p := p) (Pi.single i 1)
  refine ⟨c, hc.trans (funext fun j ↦ ?_)⟩
  rw [Pi.basisFun_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- **The continuous one-cocycles of `SurfaceProP p g` in `ℚ_p` are `ℚ_p^{2g}`**, by evaluation
at the generators. -/
def contZ1EquivFun : contZ1 (triv p g) ≃ₗ[ℚ_[p]] (Fin (2 * g) → ℚ_[p]) :=
  LinearEquiv.ofBijective evalGen ⟨evalGen_injective, evalGen_surjective⟩

/-- **`H¹(SurfaceProP p g, ℚ_p) ≅ ℚ_p^{2g}`** for the trivial action. -/
def continuousCohomologyOneEquivFun :
    continuousCohomology 1 (triv p g) ≃ₗ[ℚ_[p]] (Fin (2 * g) → ℚ_[p]) :=
  (LinearEquiv.ofBijective (cocycleClassₗ continuous_triv)
    ⟨cocycleClass_injective_of_trivial continuous_triv triv_apply,
      cocycleClass_surjective continuous_triv⟩).symm.trans contZ1EquivFun

end SectionConjecture.Standard.SurfaceH1Rat
