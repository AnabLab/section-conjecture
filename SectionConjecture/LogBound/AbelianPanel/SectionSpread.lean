import Mathlib.AlgebraicGeometry.Noetherian
import OAI.NumberTheory.Transcendence.MixedTate.AV.Basic
import OAI.NumberTheory.Transcendence.Geo.Limit.Examples
import OAI.NumberTheory.Transcendence.Geo.Limit.Base

/-!
# Spreading a section over the chart

For #2719, #2721. Keep the finitely many chart functions needed by the
section among the functions to retain in the rational chart.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence Spread

namespace SectionConjecture.LogBound.AbelianPanel

variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {G : AGp (Sp K)}

/-- A section over a scalar chart descends to a finitely generated
subalgebra of the same ring, with no restriction of its domain. -/
theorem section_finite (x : G.pt (Sp.pt (algebraMap K R))) :
    ∃ s : Finset R,
      let B := Algebra.adjoin K (s : Set R)
      ∃ y : G.pt (Sp.pt (algebraMap K B)),
        G.map B.val.toRingHom (by rw [Sp.pt_map]; rfl) y = x := by
  have : LocallyOfFinitePresentation G.alg.π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  let X := (RingTower.fg K R).spec
  let i := (∅ : Finset R)
  let A := Algebra.adjoin K (i : Set R)
  let a : X.obj ↑i ⟶ Sp K := Sp.map (algebraMap K A)
  have hx : x.val.hom ≫ G.alg.π = X.map (le_top (a := ↑i)) ≫ a := by
    change x.val.hom ≫ G.alg.π = Sp.map A.val.toRingHom ≫ Sp.map (algebraMap K A)
    rw [← Sp.map_comp]
    exact congrArg Scheme.pt.hom x.property
  obtain ⟨j, hj, hij, g, hg, he⟩ := (X.descends_map WithTop.coe_ne_top
    G.alg.π a x.val.hom hx).exists_stage
  obtain ⟨s, rfl⟩ := WithTop.ne_top_iff_exists.mp hj
  let B := Algebra.adjoin K (s : Set R)
  have e : g ≫ G.alg.π = Sp.map (algebraMap K B) := by
    rw [he]
    let f : A →ₐ[K] B := Subalgebra.inclusion
      (Algebra.adjoin_mono (show (i : Set R) ⊆ (s : Set R) from (WithTop.coe_le_coe.mp hij : i ≤ s)))
    change Sp.map f.toRingHom ≫ Sp.map (algebraMap K A) = _
    rw [← Sp.map_comp]
    rfl
  refine ⟨s, ⟨⟨g⟩, Scheme.pt.ext e⟩, ?_⟩
  exact Subtype.ext (Scheme.pt.ext hg)

/-- The same finite list works for every faithful model containing it,
so it can be adjoined to all other lists before the model is chosen. -/
theorem section_retained (x : G.pt (Sp.pt (algebraMap K R))) :
    ∃ s : Finset R, ∀ {A : Type} [CommRing A] (ρ : K →+* A) (f : A →+* R),
      Function.Injective f → ∀ e : f.comp ρ = algebraMap K R,
      (∀ r ∈ s, r ∈ Set.range f) →
      ∃ z : G.pt (Sp.pt ρ), G.map f (by rw [Sp.pt_map, e]) z = x := by
  obtain ⟨s, y, hy⟩ := section_finite x
  refine ⟨s, ?_⟩
  intro A _ ρ f hf e hs
  let B := Algebra.adjoin K (s : Set R)
  let := ρ.toAlgebra
  let q : A →ₐ[K] R := ⟨f, fun a => RingHom.congr_fun e a⟩
  let j := AlgEquiv.ofInjective q hf
  have hj : B ≤ q.range := Algebra.adjoin_le fun r hr => hs r hr
  let r : B →ₐ[K] A := j.symm.toAlgHom.comp (Subalgebra.inclusion hj)
  have h : (Sp.pt (algebraMap K B)).map r.toRingHom = Sp.pt ρ := by
    rw [Sp.pt_map]
    exact congrArg Sp.pt (RingHom.ext r.commutes)
  have eq : f.comp r.toRingHom = B.val.toRingHom := by
    ext a
    exact congrArg Subtype.val (j.apply_symm_apply (Subalgebra.inclusion hj a))
  refine ⟨G.map r.toRingHom h y, ?_⟩
  rw [AGp.map_map, ← hy]
  apply Subtype.ext
  change y.val.map (f.comp r.toRingHom) = y.val.map _
  rw [eq]

end SectionConjecture.LogBound.AbelianPanel
