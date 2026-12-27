import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Basic
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.High
import SectionConjecture.AbelianVarieties.Cube.Parallelogram
import SectionConjecture.AbelianVarieties.RationalPoints
import SectionConjecture.AbelianVarieties.Represented
import SectionConjecture.AbelianVarieties.Subvariety.Component
import SectionConjecture.LogBound.Projection.Recovery
import SectionConjecture.Standard.EndFinite.Curve
import SectionConjecture.Standard.Projective
import TauCeti.LinearAlgebra.QuadraticForm.OfParallelogram

/-!
# Quadratic forms on the endomorphism ring from degrees on curves

Let `G` be an abelian variety over an algebraically closed field `k`, `L` an ample line bundle on
`G` and `C` a proper curve over `k`. For a morphism `u : C → G` put
`q(u) = deg u^*L + deg (u⁻¹)^*L`, where `u⁻¹` is the inverse for the group law of `G`. By the
theorem of the cube, `q` satisfies the parallelogram law, and `q(u) > 0` if `u` is not constant.

Restricting endomorphisms of `G` to a suitable curve `C ⊆ G` gives, for each `φ ≠ 0` in `End(G)`,
an additive map `End(G) → ℤ` that does not vanish at `φ` (`exists_addMonoidHom_ne_zero`). This
replaces the degree polynomial and the Tate module in Mumford, *Abelian Varieties*, §19,
Theorem 3.
-/

open CategoryTheory AlgebraicGeometry SAV OAI.NumberTheory.Transcendence
open scoped MonObj

namespace SectionConjecture.Standard.EndFinite

open AV AV.AbVarProd

noncomputable section

variable {k : Type} [Field k] {G : AbVar k} (L : G.sch.left.Line)

section Curve

variable {C : Over (Spec (.of k))}

/-- The degree of `u^*L` for a morphism `u : C → G`. -/
private def pullDegree (u : C ⟶ G.sch) : ℤ :=
  LineBundle.degree (u.left.lineMap L) C.hom

/-- `deg (u v)^*L + deg (u v⁻¹)^*L = 2 deg u^*L + deg v^*L + deg (v⁻¹)^*L`, from the theorem of
the cube. -/
private theorem pullDegree_mul_add [IsProper C.hom] (hd : Order.krullDim C.left ≤ 1)
    (u v : C ⟶ G.sch) :
    pullDegree L (u * v) + pullDegree L (u * v⁻¹) =
      2 * pullDegree L u + pullDegree L v + pullDegree L v⁻¹ := by
  let w : C ⟶ (prod G).sch := CartesianMonoidalCategory.lift u v
  have h1 : w ≫ p₁ = u := CartesianMonoidalCategory.lift_fst u v
  have h2 : w ≫ p₂ = v := CartesianMonoidalCategory.lift_snd u v
  have e (a : (prod G).sch ⟶ G.sch) :
      w.left.lineMap (a.left.lineMap L) = (w ≫ a).left.lineMap L := by
    rw [Over.comp_left, Scheme.Hom.comp_lineMap]
    rfl
  have h := ((Parallelogram.pullback_add_sub G L).pull w.left).degree_eq C.hom
  rw [map_mul, map_mul, map_mul, map_mul, e, e, e, e, e, MonObj.comp_mul, MonObj.comp_mul,
    GrpObj.comp_inv, h1, h2] at h
  simp only [LineBundle.degree_mul C.hom hd] at h
  simp only [pullDegree]
  linarith

/-- The symmetrized degree `deg u^*L + deg (u⁻¹)^*L`. -/
private def symDegree (u : C ⟶ G.sch) : ℤ := pullDegree L u + pullDegree L u⁻¹

private theorem symDegree_parallelogram [IsProper C.hom] (hd : Order.krullDim C.left ≤ 1)
    (u v : C ⟶ G.sch) :
    symDegree L (u * v) + symDegree L (u * v⁻¹) = 2 * symDegree L u + 2 * symDegree L v := by
  have h1 := pullDegree_mul_add L hd u v
  have h2 := pullDegree_mul_add L hd u⁻¹ v⁻¹
  simp only [symDegree, mul_inv, inv_inv] at h1 h2 ⊢
  linarith

/-- The pullback of an ample line bundle along a nonconstant morphism from an integral proper
curve has positive degree. -/
private theorem pullDegree_pos (hL : L.IsAmple) [IsProper C.hom] [IsIntegral C.left]
    (hd : topologicalKrullDim C.left = 1) (u : C ⟶ G.sch) {a b : C.left}
    (hab : u.left a ≠ u.left b) : 0 < pullDegree L u := by
  have : IsProper (u.left ≫ G.sch.hom) := by rw [Over.w]; infer_instance
  have : IsProper u.left := IsProper.of_comp _ G.sch.hom
  have : IsLocallyNoetherian C.left := LocallyOfFiniteType.isLocallyNoetherian C.hom
  have : CompactSpace C.left := (quasiCompact_iff_compactSpace C.hom).mp inferInstance
  have : AlgebraicGeometry.IsNoetherian C.left := {}
  have := isFinite_of_curve u.left hd.le hab
  exact (hL.pull_affine u.left).degree_pos C.hom (by rwa [← Scheme.topologicalKrullDim_eq])

private theorem symDegree_pos (hL : L.IsAmple) [IsProper C.hom] [IsIntegral C.left]
    (hd : topologicalKrullDim C.left = 1) (u : C ⟶ G.sch) {a b : C.left}
    (hab : u.left a ≠ u.left b) : 0 < symDegree L u := by
  refine add_pos (pullDegree_pos L hL hd u hab) 
    (pullDegree_pos L hL hd u⁻¹ (a := a) (b := b) fun h => hab ?_)
  have e : u.left = (u⁻¹).left ≫ (𝟙 G.sch)⁻¹.left := by
    rw [← Over.comp_left, GrpObj.comp_inv, Category.comp_id, inv_inv]
  rw [e, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, h]

end Curve

variable [IsAlgClosed k]

/-- Two endomorphisms of the scheme `G` with the same action on rational points are equal. -/
private theorem hom_ext_points {u v : G.sch ⟶ G.sch}
    (h : ∀ x : G.Point k, Additive.toMul x ≫ u = Additive.toMul x ≫ v) : u = v := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton G.sch.hom
  have hu : u.left ≫ G.sch.hom = G.sch.hom := Over.w u
  have : LocallyOfFiniteType (u.left ≫ G.sch.hom) := by rw [hu]; infer_instance
  apply Over.OverMorphism.ext
  refine ext_of_apply_eq G.sch.hom Set.univ isClosed_univ.isLocallyClosed dense_univ
    (fun x _ hx => ?_) (hu.trans (Over.w v).symm)
  obtain ⟨y, hy⟩ := exists_point_of_nonempty (G := G) (Set.singleton_nonempty x)
    hx.isLocallyClosed
  rw [← Set.mem_singleton_iff.mp hy]
  exact congrArg (fun w : spec k k ⟶ G.sch => w.left (default : PrimeSpectrum k)) (h y)

open LogBound.Projection in
/-- **Homomorphisms to `ℤ` separate the points of `End(G)`.** For a nonzero endomorphism `φ` of
an abelian variety `G` over an algebraically closed field there is an additive map
`f : End(G) → ℤ` with `f φ ≠ 0`: the polar form with `φ` of the quadratic form
`ψ ↦ deg (ψ|_C)^*L + deg (-ψ|_C)^*L`, for an ample line bundle `L` on `G` and a curve `C ⊆ G` on
which `φ` is not constant. -/
theorem exists_addMonoidHom_ne_zero (φ : ring G k) (hφ : φ ≠ 0) :
    ∃ f : ring G k →+ ℤ, f φ ≠ 0 := by
  have := AbVar.isProjective G
  obtain ⟨L, hL⟩ := IsProjective.exists_isAmple G.sch.hom
  have hrep (ψ : ring G k) : Represented ψ.val := ψ.property
  choose r hr using hrep
  have hr_add (ψ χ : ring G k) : r (ψ + χ) = r ψ * r χ := hom_ext_points fun x => by
    rw [MonObj.comp_mul, ← hr, ← hr, ← hr]
    rfl
  have hr_sub (ψ χ : ring G k) : r (ψ - χ) = r ψ * (r χ)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, ← hr_add, sub_add_cancel]
  obtain ⟨x, hx⟩ : ∃ x, φ.val x ≠ 0 := by
    by_contra! h
    exact hφ (Subtype.ext (AddMonoidHom.ext h))
  have himage (y : G.Point k) : (r φ).left (image y) = image (φ.val y) := by
    exact congrArg (fun w : spec k k ⟶ G.sch => w.left (default : PrimeSpectrum k)) (hr φ y).symm
  have := GeometricallyIntegral.isIntegral_of_subsingleton G.sch.hom
  have h0 := isClosed_image (0 : G.Point k)
  obtain ⟨C, i, _, _, hdim, ⟨a, ha⟩, hC⟩ := exists_curve G.sch.hom h0
    (Z := (r φ).left ⁻¹' {image 0}) (h0.preimage (r φ).left.continuous)
    (fun h => hx (image_injective ((himage x).symm.trans (Set.eq_univ_iff_forall.mp h (image x)))))
    (by rw [Set.mem_preimage, himage, map_zero]; rfl)
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := Set.not_subset.mp hC
  let D : Over (Spec (.of k)) := Over.mk (i ≫ G.sch.hom)
  let j : D ⟶ G.sch := Over.homMk i
  have : IsProper D.hom := inferInstanceAs (IsProper (i ≫ G.sch.hom))
  have : IsIntegral D.left := ‹IsIntegral C›
  have hd : Order.krullDim D.left ≤ 1 := by
    rw [← Scheme.topologicalKrullDim_eq]
    exact hdim.le
  let q (ψ : ring G k) : ℤ := symDegree L (j ≫ r ψ)
  have hq (ψ χ : ring G k) : q (ψ + χ) + q (ψ - χ) = 2 • q ψ + 2 • q χ := by
    simp only [q, hr_add, hr_sub, MonObj.comp_mul, GrpObj.comp_inv]
    exact symDegree_parallelogram L hd _ _
  let Q := TauCeti.QuadraticMap.ofParallelogram (smul_right_injective ℤ two_ne_zero) hq
  refine ⟨(QuadraticMap.polarBilin Q φ).toAddMonoidHom, ?_⟩
  have hpos : 0 < q φ := by
    refine symDegree_pos L hL (C := D) hdim (j ≫ r φ) (a := a) (b := b) fun h => hb ?_
    have h' : (r φ).left (i a) = (r φ).left (i b) := h
    rw [Set.mem_preimage, ← h', ha, himage, map_zero]
    rfl
  change QuadraticMap.polar Q φ φ ≠ 0
  rw [QuadraticMap.polar_self, show Q φ = q φ from
    TauCeti.QuadraticMap.ofParallelogram_apply _ hq φ]
  simpa using hpos.ne'

end

end SectionConjecture.Standard.EndFinite
