import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Spec
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.FieldTheory.Galois.Basic

/-!
# Galois descent of morphisms of schemes

Item A4c of the Theorem 5.1 work list (#557). In §5 (`sec:metrotower`, splitglobal.tex l.50–59)
the deck group of `C_n/X` acts on the Jacobian `J_n` only geometrically, and the factor `F_n` "is
defined over `K` up to isogeny. The set is stable under `G_K` and unit powers, so the sum of the
character idempotents is rational and the resulting endomorphism up to isogeny descends." The
descent step is Galois descent of morphisms, stated here for a finite Galois extension `L/K`.

For a scheme `X` over `K`, write `X_L` for its base change and, for `σ ∈ Gal(L/K)`,
`galoisConj X σ : X_L → X_L` for the automorphism `id_X × Spec σ` of the underlying scheme. A
morphism `f : X_L → Y_L` over `L` commutes with these automorphisms exactly when it is fixed by
the Galois action on morphisms.
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory Limits

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- The base change `X_L` of a scheme over `K`. -/
noncomputable abbrev baseChangeField (L : Type) [Field L] [Algebra K L]
    (X : Over (Spec (.of K))) : Over (Spec (.of L)) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj X

theorem spec_map_galois_comp (σ : L ≃ₐ[K] L) :
    Spec.map (CommRingCat.ofHom (σ : L →+* L)) ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) =
      Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext a
  exact σ.commutes a

/-- The automorphism `id_X × Spec σ` of the underlying scheme of `X_L`, for `σ ∈ Gal(L/K)`. -/
noncomputable def galoisConj (X : Over (Spec (.of K))) (σ : L ≃ₐ[K] L) :
    (baseChangeField L X).left ⟶ (baseChangeField L X).left :=
  pullback.map X.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) X.hom
    (Spec.map (CommRingCat.ofHom (algebraMap K L))) (𝟙 _)
    (Spec.map (CommRingCat.ofHom (σ : L →+* L))) (𝟙 _) (by simp)
    (by rw [Category.comp_id, spec_map_galois_comp])

/-- **Standard result.** Galois descent of morphisms: for a finite Galois extension `L/K` and
schemes `X`, `Y` over `K`, a morphism `X_L → Y_L` over `L` that commutes with the action of
`Gal(L/K)` is the base change of a unique morphism `X → Y` over `K`. This is fpqc descent of
morphisms along `Spec L → Spec K`. A. Grothendieck, *Revêtements étales et groupe fondamental*
(SGA 1), Exposé VIII, §5; S. Bosch, W. Lütkebohmert and M. Raynaud, *Néron Models*, Springer,
1990, §6.1 and §6.2; the Stacks Project, Chapter "Descent", section on descent of morphisms.

Searched Mathlib, TauCeti and openai/math. Mathlib has fpqc descent for modules only partially
and nothing for morphisms of schemes; openai/math's Picard descent in this project
(`Standard/PicardDescent.lean`) descends a specific object, not morphisms in general. -/
theorem existsUnique_galoisDescent_hom [FiniteDimensional K L] [IsGalois K L]
    (X Y : Over (Spec (.of K))) (f : baseChangeField L X ⟶ baseChangeField L Y)
    (hf : ∀ σ : L ≃ₐ[K] L, galoisConj X σ ≫ f.left = f.left ≫ galoisConj Y σ) :
    ∃! g : X ⟶ Y, (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).map g = f := by
  sorry

end SectionConjecture.Standard
