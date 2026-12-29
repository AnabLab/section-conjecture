import SectionConjecture.LogBound.TraceCharts.PeriodParameter
import SectionConjecture.LogBound.TraceCharts.LeftPeriod

/-!
# A family of projected points for varying embeddings

Trperiod 981–1013. The affine chart varies with the extension of the
embedding, while the ground variety is fixed. Retain joint continuity
and holomorphy in the designated coordinates.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open SAV AV Filter Topology AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Vertical Trace TraceRows InverseChart Counterexample.Coordinates Projection.Geometry
open OAI.NumberTheory.Transcendence.Analytic

variable {F : Type} [Field F] [Algebra F ℂ] {A : AbVar F} {R I Y : Type}
  [CommRing R] [Fintype I] [TopologicalSpace Y]
  (π : Sp R ⟶ (model A).alg.X) (v : Y → (I → ℂ) → R →+* ℂ)

/-- Project the entire family before restricting to any individual
embedding. Outside its domain of definition use the identity. -/
theorem joint_projection {y : Y}
    (h₀ : ∀ᶠ θ in 𝓝 y, π.pt (Sp.pt (v θ 0)) = (0 : (model A).pt (base F ℂ)).val)
    (h : ∀ᶠ z in 𝓝 (y, (0 : I → ℂ)),
      (model A).alg.π.pt (π.pt (Sp.pt (v z.1 z.2))) = base F ℂ ∧
      (∀ r, ContinuousAt (fun x : Y × (I → ℂ) => v x.1 x.2 r) z) ∧
      ∀ r, AnalyticAt ℂ (fun w => v z.1 w r) z.2) :
    ∃ p : Y → (I → ℂ) → (model A).pt (base F ℂ), (∀ᶠ θ in 𝓝 y, p θ 0 = 0) ∧
      ∀ᶠ z in 𝓝 (y, (0 : I → ℂ)),
        (p z.1 z.2).val = π.pt (Sp.pt (v z.1 z.2)) ∧
        ContinuousAt (fun x : Y × (I → ℂ) => p x.1 x.2) z ∧ HolAt (p z.1) z.2 := by
  classical
  obtain ⟨D, hd, ho, hy⟩ := mem_nhds_iff.mp h
  let p (θ : Y) (w : I → ℂ) : (model A).pt (base F ℂ) :=
    if h : (θ, w) ∈ D then (model A).mkPt _ (hd h).1 else 0
  have hp (z : Y × (I → ℂ)) (hz : z ∈ D) :
      (p z.1 z.2).val = π.pt (Sp.pt (v z.1 z.2)) := by
    unfold p
    rw [dite_eq_left hz, AGp.val_mkPt]
  have hc : ContinuousOn (fun z : Y × (I → ℂ) => p z.1 z.2) D := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply AGp.isEmbedding_val.continuous_iff.mpr
    have hc : Continuous (fun z : D => Sp.pt (v z.val.1 z.val.2)) :=
      Sp.continuous_pt fun r =>
        (show ContinuousOn (fun z : Y × (I → ℂ) => v z.1 z.2 r) D from
          fun _ hz => ((hd hz).2.1 r).continuousWithinAt).domRestrict
    exact (π.continuous_pt.comp hc).congr fun z => (hp _ z.property).symm
  refine ⟨p, ?_, ?_⟩
  · filter_upwards [h₀] with θ hθ
    by_cases hz : (θ, (0 : I → ℂ)) ∈ D
    · exact AGp.pt.ext ((hp _ hz).trans hθ)
    exact dite_eq_right hz
  · filter_upwards [ho.mem_nhds hy] with z hz
    refine ⟨hp z hz, hc.continuousAt (ho.mem_nhds hz), AGp.regAt_pt_iff.mpr ?_⟩
    have hn : ∀ᶠ w in 𝓝 z.2, (z.1, w) ∈ D :=
      (continuousAt_const.prodMk_nhds continuousAt_id).eventually (ho.eventually_mem hz)
    have hv : HolAt (fun w => Sp.pt (v z.1 w)) z.2 :=
      Sp.regAt_pt_iff.mpr (regAt_pi'.mpr (hn.mono fun _ hw r =>
        holAt_iff.mpr ((hd hw).2.2 r)))
    exact ((π.regAt_pt _).comp hv).congr (hn.mono fun w hw => (hp (z.1, w) hw).symm)

section Chart

variable {k : Type} [Field k] {G : AbVar k} {incl : F →+* k}
  (a : SFT.Cart (Sp.map incl) (model G).alg (model A).alg) (T : OriginChart G)

omit [Algebra F ℂ] in
/-- The projection of an affine chart point restricts on the ground
field by composing its two maps on constants. -/
theorem projection_base (χ : T.R →+* ℂ) :
    (model A).alg.π.pt ((T.emb ≫ a.hom).pt (Sp.pt χ)) =
      Sp.pt ((χ.comp (algebraMap k T.R)).comp incl) := by
  let j : Sp T.R ⟶ (model G).alg.X := T.emb
  have ht : j ≫ (model G).alg.π = Sp.map (algebraMap k T.R) := Over.w T.inclusion
  change (model A).alg.π.pt ((j ≫ a.hom).pt (Sp.pt χ)) = _
  rw [← Scheme.pt.pt_comp, Category.assoc, a.over, ← Category.assoc, ht,
    Scheme.pt.pt_comp, Sp.map_pt, Sp.map_pt, Sp.toRingHom_pt, Sp.toRingHom_pt]

variable [Algebra k ℂ] (hincl : (algebraMap k ℂ).comp incl = algebraMap F ℂ)

/-- Recognize a chart point by its projection. -/
theorem projection_value (χ : T.R →ₐ[k] ℂ) (x : (model A).pt (base F ℂ)) :
    (T.emb ≫ a.hom).pt (Sp.pt χ.toRingHom) = x.val ↔ T.point χ = pointOver hincl a x := by
  obtain ⟨y, rfl⟩ := (points A ℂ).surjective x
  rw [← projection_iff_pointOver]
  exact ⟨fun h => congrArg Scheme.pt.hom h, fun h => Scheme.pt.ext h⟩

end Chart

end SectionConjecture.LogBound.TraceCharts
