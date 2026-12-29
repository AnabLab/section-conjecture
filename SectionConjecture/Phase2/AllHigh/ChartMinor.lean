import SectionConjecture.AbelianVarieties.AtlasLine
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import OAI.NumberTheory.Transcendence.Geo.Point.Residue

/-!
# The nonvanishing locus of a regular matrix determinant

For the rank comparison in §3, `lem:ax-product` (`03-tangent.tex`, lines 218–222),
a minor nonzero at one point of an affine chart stays nonzero on an open neighbourhood
in the ambient abelian variety.
-/

set_option autoImplicit false

open AlgebraicGeometry TopologicalSpace
open scoped Topology

namespace SectionConjecture.Phase2.AllHigh

/-- A square matrix of functions regular at a complex point has nonzero determinant on
a Zariski neighborhood of that point whenever its determinant there is nonzero. -/
theorem exists_open_det_eval_ne_zero {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ}
    (f : R →ₐ[ℂ] ℂ) (b : Fin n → Fin n → (Sp R).Raw)
    (hb : ∀ i j, (Sp R).RegAt (Sp.pt f.toRingHom).support (b i j))
    (hd : (Matrix.of fun i j ↦ (Sp.pt f.toRingHom).eval (b i j)).det ≠ 0) :
    ∃ U : Opens (Sp R), (Sp.pt f.toRingHom).support ∈ U ∧
      ∀ e : R →ₐ[ℂ] ℂ, (Sp.pt e.toRingHom).support ∈ U →
        (Matrix.of fun i j ↦ (Sp.pt e.toRingHom).eval (b i j)).det ≠ 0 := by
  let p := Sp.pt f.toRingHom
  let T := (Sp R).regAtSubring p.support
  let M : Matrix (Fin n) (Fin n) T := Matrix.of fun i j ↦ ⟨b i j, hb i j⟩
  let d : (Sp R).Raw := M.det
  have heval (a : (Sp R).pt ℂ) : a.eval d = (Matrix.of fun i j ↦ a.eval (b i j)).det :=
    (a.eval.comp T.subtype).map_det M
  have hreg : (Sp R).RegAt p.support d := M.det.property
  have hunit : IsUnit (d p.support) := (p.eval_ne_zero_iff d).mp ((heval p).symm ▸ hd)
  obtain ⟨V, hV, hopen, hp⟩ := mem_nhds_iff.mp (hreg.eventually_isUnit hunit)
  refine ⟨⟨V, hopen⟩, hp, fun e he ↦ ?_⟩
  rw [← heval (Sp.pt e.toRingHom)]
  exact ((Sp.pt e.toRingHom).eval_ne_zero_iff d).mpr (hV he)

open SAV AV


/-- A determinant represented by regular functions on an affine chart is nonzero on
an open neighborhood of any point where its value is nonzero. -/
theorem exists_open_chart_det {A : AbVar ℂ} {n : ℕ} (C : AV.Chart A) (f : C.R →ₐ[ℂ] ℂ)
    (b : Fin n → Fin n → (Sp C.R).Raw) (d : A.Point ℂ → Fin n → Fin n → ℂ)
    (hb : ∀ i j, (Sp C.R).RegAt (Sp.pt f.toRingHom).support (b i j))
    (he : ∀ (e : C.R →ₐ[ℂ] ℂ) i j, (Sp.pt e.toRingHom).eval (b i j) = d (C.point e) i j)
    (hd : (Matrix.of (d (C.point f))).det ≠ 0) :
    ∃ U : Set A.sch.left, IsOpen U ∧ image (C.point f) ∈ U ∧
      ∀ x : A.Point ℂ, image x ∈ U → (Matrix.of (d x)).det ≠ 0 := by
  have heval (e : C.R →ₐ[ℂ] ℂ) :
      (Matrix.of fun i j ↦ (Sp.pt e.toRingHom).eval (b i j)).det =
        (Matrix.of (d (C.point e))).det := by
    congr 1
    ext i j
    exact he e i j
  obtain ⟨V, hV, hdet⟩ := exists_open_det_eval_ne_zero f b hb ((heval f).symm ▸ hd)
  have hsupport (x : A.Point ℂ) : (schemePt x).support = image x :=
    congrArg (Additive.toMul x).left (Subsingleton.elim (α := PrimeSpectrum ℂ) _ _)
  have himage (e : C.R →ₐ[ℂ] ℂ) : image (C.point e) = C.emb (Sp.pt e.toRingHom).support := by
    rw [← hsupport]
    rfl
  refine ⟨C.emb '' (V : Set (Sp C.R)), C.emb.isOpenEmbedding.isOpenMap _ V.isOpen,
    ⟨_, hV, (himage f).symm⟩, ?_⟩
  intro x hx
  obtain ⟨y, hy, hyx⟩ := hx
  obtain ⟨e, rfl⟩ := (C.exists_point_iff x).mpr (by
    rw [hsupport]
    exact ⟨y, hyx⟩)
  have hye : y = (Sp.pt e.toRingHom).support :=
    C.emb.isOpenEmbedding.injective (hyx.trans (himage e))
  exact heval e ▸ hdet e (hye ▸ hy)

end SectionConjecture.Phase2.AllHigh
