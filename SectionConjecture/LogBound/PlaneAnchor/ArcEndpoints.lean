import SectionConjecture.LogBound.PlaneAnchor.AffineInverse
import SectionConjecture.LogBound.PlaneAnchor.LocalBlocks
import SectionConjecture.LogBound.PlaneAnchor.PencilCentre

/-!
# Paired readings on an exterior path with prescribed endpoints

The same continuous path in the central plane curve fixes the subdivision
and the projections in both pencils. Only the two endpoint sections are
supplied. The intermediate vertices are continued in their own discs.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Arc

open Filter Topology
open scoped unitInterval

variable {S G J : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : Node.Pencil S G} {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ}
    {p : S} {g : G} {γ : I → ℂ × ℂ}

/-- A pair of endpoint sections, for example those of a labelled seam at a fixed phase. -/
structure Endpoint (F : Node.Pencil S G) (p : S) (g : G) where
  moving : S × G × ℂ → ℂ × ℂ
  reference : S × G × ℂ → ℂ × ℂ
  analytic : AnalyticAt ℂ moving (p, g, 0)
  analytic₀ : AnalyticAt ℂ reference (p, 0, 0)
  fibre : ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), F.equation (y, moving y) = 0
  fibre₀ : ∀ᶠ y in 𝓝 (p, (0 : G), (0 : ℂ)), F.equation (y, reference y) = 0
  face : ∀ᶠ t in 𝓝 (p, g), moving (t.1, t.2, 0) = reference (t.1, 0, 0)

/-- The same regularity test on the central plane curve works on either side. -/
theorem smoothAt_face {z : ℂ × ℂ} (hz : F.central (p, z) = 0)
    (hn : fderiv ℂ (fun x => F.central (p, x)) z ≠ 0)
    (hf : AnalyticAt ℂ F.equation ((p, g, 0), z))
    (hB : ∀ j, AnalyticAt ℂ (B j) ((p, g, 0), z)) :
    SmoothAt F.equation B (p, g, 0) z := by
  refine ⟨hf, (F.equation_face p g z).trans hz, ?_, hB⟩
  have hn' : fderiv ℂ (fun x => F.equation ((p, g, 0), x)) z ≠ 0 := by
    simpa only [Node.Pencil.equation_face] using hn
  exact Or.symm (Node.partial_ne_of_fibre hf.differentiableAt hn')

namespace Chain

variable (H : Chain F.equation B (fun y => y.2.2) (p, g, 0) (p, 0, 0) γ)
    {a b : Endpoint F p g}

/-- Retain the two vertex systems and the common germ of their readings. -/
structure PairedVertices (a b : Endpoint F p g) : Prop where
  moving : H.Vertices (p, g, 0) (H.first a.moving b.moving)
  reference : H.Vertices (p, 0, 0) (H.second a.reference b.reference)
  vertices : ∀ᶠ t in 𝓝 (p, g), ∀ i,
    H.first a.moving b.moving i (t.1, t.2, 0) = H.second a.reference b.reference i (t.1, 0, 0)
  values : ∀ᶠ t in 𝓝 (p, g), ∀ i : Fin H.n, ∀ j,
    let D := H.pair (H.centre i)
    let v := H.first a.moving b.moving
    let v₀ := H.second a.reference b.reference
    D.left.value (v i.castSucc) (v i.succ) j (t.1, t.2, 0) =
      D.right.value (v₀ i.castSucc) (v₀ i.succ) j (t.1, 0, 0)

/-- The endpoint equations used by the exterior product are literal equalities of sections. -/
theorem first_ends (a b : Endpoint F p g) :
    H.first a.moving b.moving 0 = a.moving ∧
      H.first a.moving b.moving (Fin.last H.n) = b.moving :=
  ⟨H.vertices_start a.moving b.moving (fun t => (H.pair t).left.vertex),
    H.vertices_finish a.moving b.moving (fun t => (H.pair t).left.vertex)⟩

theorem second_ends (a b : Endpoint F p g) :
    H.second a.reference b.reference 0 = a.reference ∧
      H.second a.reference b.reference (Fin.last H.n) = b.reference :=
  ⟨H.vertices_start a.reference b.reference (fun t => (H.pair t).right.vertex),
    H.vertices_finish a.reference b.reference (fun t => (H.pair t).right.vertex)⟩

theorem paired_vertices [Finite J]
    (h : ∀ t, SmoothAt F.equation B (p, g, 0) (γ t))
    (h₀ : ∀ t, SmoothAt F.equation B (p, 0, 0) (γ t))
    (hB : ∀ t j, ∀ᶠ r in 𝓝 ((p, g), γ t),
      B j ((r.1.1, r.1.2, 0), r.2) = B j ((r.1.1, 0, 0), r.2))
    (ha : a.moving (p, g, 0) = γ 0) (hb : b.moving (p, g, 0) = γ 1) :
    H.PairedVertices a b := by
  have hu : Tendsto (fun t : S × G => (t.1, t.2, (0 : ℂ))) (𝓝 (p, g)) (𝓝 (p, g, 0)) :=
    continuousAt_fst.tendsto.prodMk_nhds (continuousAt_snd.tendsto.prodMk_nhds tendsto_const_nhds)
  have hu₀ : Tendsto (fun t : S × G => (t.1, (0 : G), (0 : ℂ))) (𝓝 (p, g)) (𝓝 (p, 0, 0)) :=
    continuousAt_fst.tendsto.prodMk_nhds tendsto_const_nhds
  have eq (t : I) : ∀ᶠ r in 𝓝 ((p, g), γ t),
      F.equation ((r.1.1, r.1.2, 0), r.2) = F.equation ((r.1.1, 0, 0), r.2) := by
    exact Eventually.of_forall fun _ => by simp only [Node.Pencil.equation_face]
  have hv := H.first_vertices a.analytic b.analytic ha hb (a.fibre.and b.fibre)
  have hv₀ := H.second_vertices a.analytic₀ b.analytic₀
    (a.face.self_of_nhds.symm.trans ha) (b.face.self_of_nhds.symm.trans hb)
    (a.fibre₀.and b.fibre₀)
  have agree := H.vertices_face (a := a.moving) (b := b.moving)
    (a' := a.reference) (b' := b.reference) hu hu₀ eq a.face b.face
  exact ⟨hv, hv₀, agree,
    H.face (v' := H.second a.reference b.reference) h h₀ hu hu₀ eq hB hv agree⟩

namespace PairedVertices

variable {H} (R : H.PairedVertices a b)

/-- Agreement at the two origins, in the order used by Chain.periodBlock. -/
theorem agree (R : H.PairedVertices a b) :
    ∀ i : Fin H.n, ∀ j, let D := H.pair (H.centre i)
      let v := H.first a.moving b.moving
      let v₀ := H.second a.reference b.reference
      D.left.value (v i.castSucc) (v i.succ) j (p, g, 0) =
        D.right.value (v₀ i.castSucc) (v₀ i.succ) j (p, 0, 0) :=
  R.values.self_of_nhds

/-- The exterior block carries the moving expansion and the reference primitives. -/
def block : PeriodBlock J (p, g, (0 : ℂ)) (fun y => y.2.2) (p, (0 : G), (0 : ℂ)) :=
  H.periodBlock (v' := H.second a.reference b.reference) R.moving R.agree

theorem positive : 0 < R.block.size :=
  H.periodBlock_pos (v' := H.second a.reference b.reference) R.moving R.agree

/-- Both entries are analytic even though the old path is only continuous. -/
theorem analytic (j : J) (i : Fin H.n) :
    AnalyticAt ℂ (R.block.finitePart j i) (p, g, 0) ∧
    AnalyticAt ℂ (R.block.reference j i) (p, 0, 0) :=
  ⟨(R.block.expansion j i).regular, (H.comparison_readings R.reference i j).regular⟩

theorem total_face :
    ∀ᶠ t in 𝓝 (p, g), ∀ j,
      (∑ i, R.block.finitePart j i (t.1, t.2, 0)) = R.block.total j (t.1, 0, 0) := by
  filter_upwards [R.values] with t ht j
  exact Finset.sum_congr rfl fun i _ => ht i j

end PairedVertices
end Chain

/-- A continuous affine arc in the smooth central locus gives a single
subdivision for both readings, with all vertex and germ comparisons. -/
theorem paired_chain [FiniteDimensional ℂ S] [FiniteDimensional ℂ G] [Finite J]
    (hγ : Continuous γ) (hz : ∀ t, F.central (p, γ t) = 0)
    (hn : ∀ t, fderiv ℂ (fun z => F.central (p, z)) (γ t) ≠ 0)
    (hf : ∀ k : G, k = g ∨ k = 0 → ∀ t, AnalyticAt ℂ F.equation ((p, k, 0), γ t))
    (hB : ∀ k : G, k = g ∨ k = 0 → ∀ t j, AnalyticAt ℂ (B j) ((p, k, 0), γ t))
    (he : ∀ t j, ∀ᶠ r in 𝓝 ((p, g), γ t),
      B j ((r.1.1, r.1.2, 0), r.2) = B j ((r.1.1, 0, 0), r.2))
    (a b : Endpoint F p g) (ha : a.moving (p, g, 0) = γ 0) (hb : b.moving (p, g, 0) = γ 1) :
    ∃ H : Chain F.equation B (fun y => y.2.2) (p, g, 0) (p, 0, 0) γ, H.PairedVertices a b := by
  have h (k : G) (hk : k = g ∨ k = 0) (t : I) :=
    smoothAt_face (B := B) (hz t) (hn t) (hf k hk t) (hB k hk t)
  obtain ⟨H⟩ := chain (fun y : S × G × ℂ => y.2.2) hγ (h g (.inl rfl)) (h 0 (.inr rfl))
  exact ⟨H, H.paired_vertices (a := a) (b := b) (h g (.inl rfl)) (h 0 (.inr rfl)) he ha hb⟩

end SectionConjecture.LogBound.PlaneAnchor.Arc
