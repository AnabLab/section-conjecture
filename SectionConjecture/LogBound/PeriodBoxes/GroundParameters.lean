import SectionConjecture.LogBound.TraceCharts.ChartEvaluation
import OAI.NumberTheory.Transcendence.Geo.Smooth.Affine

/-!
# Prescribed ground parameters for the perturbation

Trperiod 982–1013 and trmean 316–323. Choose the rational Lie basis
dual to the given chart functions. The perturbation then uses those
same functions over every embedding of the ground field.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodBoxes.Origin

open AlgebraicGeometry CategoryTheory SAV AV Vertical OAI.NumberTheory.Transcendence

variable {F : Type} [Field F] {A : AbVar F} {g : ℕ} (O : OriginChart A)
  (a : Fin g → O.R)

/-- The prescribed functions give local coordinates at any point of the open. -/
private theorem chart_of_rawMap (ha : (algebraMap F O.R).FormalChart a)
    (f : Fin g → A.sch.left.Raw) (hf : ∀ i, O.emb.rawMap (f i) = Sp.raw (a i))
    {p : A.sch.left} (hp : p ∈ O.emb.opensRange) :
    A.sch.hom.Chart p (fun i => f i p) := by
  obtain ⟨y, rfl⟩ := hp
  apply (Scheme.Hom.chart_iff_open O.emb y _).mpr
  have he : O.emb ≫ A.sch.hom = Sp.map (algebraMap F O.R) := O.inclusion.w
  have hz : O.emb.mapOs y ∘ (fun i => f i (O.emb y)) = fun i => Sp.raw (a i) y :=
    funext fun i => congrFun (hf i) y
  rw [he, hz]
  exact Sp.chart_map (RingHom.finitePresentation_algebraMap.mpr
    (Algebra.FinitePresentation.of_finiteType.mp inferInstance)) ha y

/-- An étale tuple on the ground chart gives the perturbation coordinates
with exactly the prescribed restrictions. -/
theorem exists_of_formalChart (ha : (algebraMap F O.R).FormalChart a) :
    ∃ q : Origin A g, ∀ i, O.emb.rawMap (q.f i) = Sp.raw (a i) := by
  choose f hf using fun i => O.emb.rawMap_surjective (Sp.raw (a i))
  let x := (0 : (model A).ratPt).val
  have hx : x.support ∈ O.emb.opensRange :=
    (O.exists_point_iff (0 : A.Point F)).mp ⟨O.origin, O.point_origin⟩
  have h : (model A).alg.π.Chart x.support (fun i => f i x.support) :=
    chart_of_rawMap O a ha f hf hx
  let e : (model A).ratLie ≃ₗ[F] (Fin g → F) :=
    (AGp.Lie.tanEquiv (model A) (Sp.pt (.id F))).trans
      (LinearEquiv.ofBijective _ (h.bijective_tangentEval (x := x)))
  exact ⟨⟨.ofEquivFun e, f, fun i => TraceCharts.regAt_of_rawMap O hx (a i) (hf i),
    fun _ _ => rfl⟩, hf⟩

/-- If the prescribed parameters vanish at the origin, their values are
the displacement coordinates over every extension field. -/
theorem coords_of_rawMap (hzero : ∀ i, O.origin (a i) = 0)
    (q : Origin A g) (hf : ∀ i, O.emb.rawMap (q.f i) = Sp.raw (a i))
    {K : Type} [Field K] [Algebra F K] (x : O.R →ₐ[F] K) :
    q.coords (points A K (O.point x)) = fun i => x (a i) := by
  have h₀ : points A K (O.point (O.atZero K)) = 0 := by rw [O.point_atZero, map_zero]
  funext i
  rw [coords, ← h₀]
  let t : A.sch.left.Raw := q.f i
  have ht : O.emb.rawMap t = Sp.raw (a i) := hf i
  change (schemePt (O.point x)).eval t - (schemePt (O.point (O.atZero K))).eval t = _
  rw [Chart.eval_point, Chart.eval_point, ht, Sp.eval_raw, Sp.eval_raw,
    Sp.toRingHom_pt, Sp.toRingHom_pt]
  change x (a i) - algebraMap F K (O.origin (a i)) = _
  rw [hzero, map_zero, sub_zero]

end SectionConjecture.LogBound.PeriodBoxes.Origin
