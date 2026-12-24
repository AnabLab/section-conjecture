import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import OAI.NumberTheory.ShaAV.Pow.Affine

/-!
# Infinitesimal lifting for smooth morphisms: local lifts and gluing

The two steps of the proof that a smooth morphism `f : X → Y` is formally smooth (Stacks
Project, Tag 02H6, proof of Lemma 37.11.7). Let `Spec D' → Spec D` be a first-order thickening
of affine schemes, given by a surjection `g : D → D'` whose kernel has square zero.

* Local lifts exist: every point of `Spec D` lies in a basic open `D(r)` over which the lifting
  problem is solved, because `a` maps `D(g r)` into an affine open of `X` lying over an affine
  open of `Y`, and there smoothness of the ring map gives the lift
  (`exists_localLift_of_smooth`).
* Local lifts glue (`exists_lift_of_smooth_of_span`, a standard result left open here).
-/

open AlgebraicGeometry CategoryTheory SAV.Infinitesimal

namespace SectionConjecture.Standard

variable {D D' : Type} [CommRing D] [CommRing D']

/-- A surjection whose kernel squares to zero is surjective on prime spectra. -/
theorem specMap_surjective_of_sq_eq_zero (g : D →+* D') (hg : Function.Surjective g)
    (h₂ : ∀ s t, g s = 0 → g t = 0 → s * t = 0) :
    Function.Surjective (Spec.map (CommRingCat.ofHom g)) := by
  change Function.Surjective (PrimeSpectrum.comap g)
  intro x
  change x ∈ Set.range (PrimeSpectrum.comap g)
  rw [range_comap_of_surjective _ _ hg, PrimeSpectrum.mem_zeroLocus]
  intro u hu
  exact x.isPrime.mem_of_pow_mem 2 (by rw [sq, h₂ u u hu hu]; exact zero_mem _)

/-- Lifting along a square-zero thickening of rings for a smooth ring map. -/
theorem exists_ringHom_lift_of_smooth {A B : CommRingCat.{0}} (ψ : A ⟶ B) (hψ : ψ.hom.Smooth)
    (g : D →+* D') (hg : Function.Surjective g) (h₂ : ∀ s t, g s = 0 → g t = 0 → s * t = 0)
    (α : B ⟶ .of D') (β : A ⟶ .of D) (h : ψ ≫ α = β ≫ CommRingCat.ofHom g) :
    ∃ φ : B ⟶ .of D, ψ ≫ φ = β ∧ φ ≫ CommRingCat.ofHom g = α := by
  let := ψ.hom.toAlgebra
  let := β.hom.toAlgebra
  let : Algebra A D' := (g.comp β.hom).toAlgebra
  have : Algebra.Smooth A B := hψ
  let gA : D →ₐ[A] D' := { g with commutes' := fun _ => rfl }
  let αA : B →ₐ[A] D' := { α.hom with commutes' := fun x => congr($(h).hom x) }
  have hnil : IsNilpotent (RingHom.ker (gA : D →+* D')) := by
    refine ⟨2, ?_⟩
    rw [sq, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro r hr s hs
    rw [Ideal.mem_bot]
    exact h₂ r s (RingHom.mem_ker.mp hr) (RingHom.mem_ker.mp hs)
  let φ := Algebra.FormallySmooth.liftOfSurjective αA gA hg hnil
  refine ⟨CommRingCat.ofHom φ.toRingHom, ?_, ?_⟩
  · ext x
    exact φ.commutes x
  · ext x
    exact Algebra.FormallySmooth.liftOfSurjective_apply αA gA hg hnil x

/-- Infinitesimal lifting when the given point lands in an affine open `U` of `X` lying over an
affine open `V` of `Y` with `Γ(Y, V) → Γ(X, U)` smooth. -/
theorem exists_lift_of_affineOpen {X Y : Scheme.{0}} (f : X ⟶ Y) (g : D →+* D')
    (hg : Function.Surjective g) (h₂ : ∀ s t, g s = 0 → g t = 0 → s * t = 0)
    (a : Spec (.of D') ⟶ X) (b : Spec (.of D) ⟶ Y)
    (h : a ≫ f = Spec.map (CommRingCat.ofHom g) ≫ b) {U : X.Opens} (hU : IsAffineOpen U)
    {V : Y.Opens} (hV : IsAffineOpen V) (e : U ≤ f ⁻¹ᵁ V) (hf : (f.appLE V U e).hom.Smooth)
    (ha : ∀ y, a y ∈ U) :
    ∃ l : Spec (.of D) ⟶ X, Spec.map (CommRingCat.ofHom g) ≫ l = a ∧ l ≫ f = b := by
  have hb : ∀ z, b z ∈ V := by
    intro z
    obtain ⟨y, rfl⟩ := specMap_surjective_of_sq_eq_zero g hg h₂ z
    rw [← Scheme.Hom.comp_apply, ← h, Scheme.Hom.comp_apply]
    exact e (ha y)
  obtain ⟨p, rfl⟩ := affine_exists hU a ha
  obtain ⟨q, rfl⟩ := affine_exists hV b hb
  rw [post_affine _ _ _ hV e, pre_affine] at h
  obtain ⟨φ, h1, h2⟩ := exists_ringHom_lift_of_smooth _ hf g hg h₂ p q (affine_injective _ h)
  exact ⟨affine hU φ, by rw [pre_affine, h2], by rw [post_affine _ _ _ hV e, h1]⟩

/-- The localization of a square-zero thickening at `r` is a square-zero thickening. -/
theorem awayMap_mul_eq_zero (g : D →+* D') (h₂ : ∀ s t, g s = 0 → g t = 0 → s * t = 0) (r : D)
    (u v : Localization.Away r) (hu : Localization.awayMap g r u = 0)
    (hv : Localization.awayMap g r v = 0) : u * v = 0 := by
  obtain ⟨⟨x, y⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers r) u
  obtain ⟨⟨x', y'⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers r) v
  simp only [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_mk',
    IsLocalization.mk'_eq_zero_iff] at hu hv
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := hu
  obtain ⟨⟨_, j, rfl⟩, hj⟩ := hv
  rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_zero_iff]
  refine ⟨⟨r ^ k * r ^ j, Submonoid.mul_mem _ ⟨k, rfl⟩ ⟨j, rfl⟩⟩, ?_⟩
  have := h₂ (r ^ k * x) (r ^ j * x') (by simpa using hk) (by simpa using hj)
  change r ^ k * r ^ j * (x * x') = 0
  linear_combination this

/-- **Local lifts.** For a smooth `f`, every point of `Spec D` lies in a basic open `D(r)` over
which the lifting problem has a solution. -/
theorem exists_localLift_of_smooth {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f] (g : D →+* D')
    (hg : Function.Surjective g) (h₂ : ∀ s t, g s = 0 → g t = 0 → s * t = 0)
    (a : Spec (.of D') ⟶ X) (b : Spec (.of D) ⟶ Y)
    (h : a ≫ f = Spec.map (CommRingCat.ofHom g) ≫ b) (x : PrimeSpectrum D) :
    ∃ r, r ∉ x.asIdeal ∧ ∃ l : Spec (.of (Localization.Away r)) ⟶ X,
      Spec.map (CommRingCat.ofHom (Localization.awayMap g r)) ≫ l =
        Spec.map (CommRingCat.ofHom (algebraMap D' (Localization.Away (g r)))) ≫ a ∧
      l ≫ f = Spec.map (CommRingCat.ofHom (algebraMap D (Localization.Away r))) ≫ b := by
  obtain ⟨x', rfl⟩ := specMap_surjective_of_sq_eq_zero g hg h₂ x
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f (a x'))) isOpen_univ
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show a x' ∈ f ⁻¹ᵁ V from hxV) (f ⁻¹ᵁ V).2
  obtain ⟨_, ⟨s', rfl⟩, hxs, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show x' ∈ ((a ⁻¹ᵁ U : (Spec (.of D')).Opens) : Set (Spec (.of D'))) from hxU)
      (a ⁻¹ᵁ U).2
  obtain ⟨s, rfl⟩ := hg s'
  refine ⟨s, hxs, ?_⟩
  have hcomm : CommRingCat.ofHom g ≫
      CommRingCat.ofHom (algebraMap D' (Localization.Away (g s))) =
      CommRingCat.ofHom (algebraMap D (Localization.Away s)) ≫
        CommRingCat.ofHom (Localization.awayMap g s) := by
    rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact congrArg CommRingCat.ofHom (IsLocalization.map_comp _).symm
  refine exists_lift_of_affineOpen f (Localization.awayMap g s)
    (Localization.awayMap_surjective_iff.mpr fun y => ?_) (awayMap_mul_eq_zero g h₂ s) _ _ ?_
    hU hV (fun _ hy => hUV hy) (f.smooth_appLE hV hU _) fun y => ?_
  · obtain ⟨z, rfl⟩ := hg y
    exact ⟨z, 0, by simp⟩
  · rw [Category.assoc, h, ← Spec.map_comp_assoc, hcomm, Spec.map_comp_assoc]
  · rw [Scheme.Hom.comp_apply]
    apply hsub
    exact (PrimeSpectrum.localization_away_comap_range (Localization.Away (g s)) (g s)).le
      ⟨y, rfl⟩

/-- **Standard result.** **Local lifts along an affine first-order thickening glue for a smooth
morphism** (Stacks Project, Tag 02H6, proof of Lemma 37.11.7). Let `f : X → Y` be smooth and
`g : D → D'` a surjective ring map whose kernel has square zero, with `a : Spec D' → X` and
`b : Spec D → Y` agreeing on `Spec D'`. If the lifting problem has a solution over each basic
open `D(r)`, `r ∈ s`, and `s` generates the unit ideal, then it has a solution over `Spec D`.

The lifts of `a` over the opens of `Spec D` form a torsor under the quasi-coherent sheaf
`Hom(a^* Ω_{X/Y}, Ker g)` (quasi-coherent as `Ω_{X/Y}` is finite locally free), and a torsor
under a quasi-coherent sheaf on an affine scheme is trivial (Stacks, Tag 02FQ, Cohomology,
Lemma 20.4.3, with Tag 01XB, Cohomology of Schemes, Lemma 30.2.2).

Searched Mathlib (`AlgebraicGeometry/Morphisms/Smooth`, `RingTheory/Smooth`), TauCeti and
OAI (`OAI/NumberTheory/ShaAV/Pow/Affine.lean` lifts only points landing in one affine open):
no gluing of infinitesimal lifts, no cohomology of quasi-coherent sheaves. Needs further
decomposition. -/
theorem exists_lift_of_smooth_of_span {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f]
    (g : D →+* D') (hg : Function.Surjective g) (h₂ : ∀ s t, g s = 0 → g t = 0 → s * t = 0)
    (a : Spec (.of D') ⟶ X) (b : Spec (.of D) ⟶ Y)
    (h : a ≫ f = Spec.map (CommRingCat.ofHom g) ≫ b) (s : Set D) (hs : Ideal.span s = ⊤)
    (hloc : ∀ r ∈ s, ∃ l : Spec (.of (Localization.Away r)) ⟶ X,
      Spec.map (CommRingCat.ofHom (Localization.awayMap g r)) ≫ l =
        Spec.map (CommRingCat.ofHom (algebraMap D' (Localization.Away (g r)))) ≫ a ∧
      l ≫ f = Spec.map (CommRingCat.ofHom (algebraMap D (Localization.Away r))) ≫ b) :
    ∃ l : Spec (.of D) ⟶ X, Spec.map (CommRingCat.ofHom g) ≫ l = a ∧ l ≫ f = b := by
  sorry

end SectionConjecture.Standard
