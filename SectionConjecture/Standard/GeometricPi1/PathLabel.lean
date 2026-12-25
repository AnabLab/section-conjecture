import OAI.NumberTheory.Transcendence.Curves.Paths.TopRealize
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Cover
import SectionConjecture.Standard.GeometricPi1.FlatLabelling

/-!
# Path functions on a triangulated surface

Let `M` be a surface with a triangulation `p` (a presentation of a finite closed mesh of openai/math
with oriented triangles). A path function on `M` with values in a group `G` is a multiplicative
function on homotopy classes of paths. Its values on the edges are a flat labelling of the
triangulation (`isFlat_label`), and they determine its values on all paths between vertices
(`pathHom_eq_of_label_eq`).
-/

noncomputable section

open Set Function Topology unitInterval
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh

namespace SectionConjecture.Standard.GeometricPi1

/-- A multiplicative function on homotopy classes of paths. -/
structure PathHom (M G : Type) [TopologicalSpace M] [Group G] where
  /-- The value on a path. -/
  toFun : ∀ {x y : M}, Path.Homotopic.Quotient x y → G
  map_trans : ∀ {x y z : M} (γ : Path.Homotopic.Quotient x y) (δ : Path.Homotopic.Quotient y z),
    toFun (γ.trans δ) = toFun γ * toFun δ

variable {M G ι : Type} [TopologicalSpace M] [Group G]

namespace PathHom

variable (F : PathHom M G) {x y : M}

theorem map_refl (x : M) : F.toFun (.refl x) = 1 := by
  have h := F.map_trans (.refl x) (.refl x)
  rw [Path.Homotopic.Quotient.refl_trans] at h
  exact left_eq_mul.mp h

theorem map_symm (γ : Path.Homotopic.Quotient x y) : F.toFun γ.symm = (F.toFun γ)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← F.map_trans, Path.Homotopic.Quotient.symm_trans, F.map_refl]

/-- The value on a path that runs through the points of `γ` in the opposite direction. -/
theorem map_reverse {x' y' : M} (γ : Path x y) (γ' : Path x' y') (h : ∀ t, γ' t = γ (σ t)) :
    F.toFun (.mk γ') = (F.toFun (.mk γ))⁻¹ := by
  obtain rfl : x' = y := by simpa using h 0
  obtain rfl : y' = x := by simpa using h 1
  rw [← F.map_symm]
  congr 1
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext h))

end PathHom

/-- The monodromy of a path is computed by a lift. -/
theorem monodromy_mk {E : Type} [TopologicalSpace E] {r : E → M} (hr : IsCoveringMap r) {x y : M}
    (γ : Path x y) (g : I → E) (hg : Continuous g) (h : ∀ t, r (g t) = γ t) :
    hr.monodromy (.mk γ) ⟨g 0, (h 0).trans γ.source⟩ = ⟨g 1, (h 1).trans γ.target⟩ := by
  refine (Covering.monodromy_eq_iff hr _ _ _).mpr ⟨.mk ⟨⟨g, hg⟩, rfl, rfl⟩, ?_⟩
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext h))

/-- The edge `(i, a)` of a triangle as a path in the surface. -/
def edgePath (P : ι → C(ℂ, M)) (e : ι × Fin 3) :
    Path (P e.1 (corner e.2)) (P e.1 (corner (e.2 + 1))) where
  toFun t := P e.1 (edge e.2 t)
  continuous_toFun := (P e.1).continuous.comp ((continuous_edge _).comp continuous_subtype_val)
  source' := by simp
  target' := by simp

/-- The labels of the edges given by a path function. -/
def label (P : ι → C(ℂ, M)) (F : PathHom M G) (e : ι × Fin 3) : G :=
  F.toFun (.mk (edgePath P e))

/-- The setting: a finite closed mesh of positively oriented triangles, and its presentation `P`
by maps defined on the whole plane, such that every triangle is embedded. -/
structure IsTriangulation (m : Mesh ι) (P : ι → C(ℂ, M)) : Prop where
  presents : m.Presents fun i ↦ P i
  closed : m.Closed
  neg : ∀ i, m.neg i = false
  inj : ∀ i, InjOn (P i) patch

namespace IsTriangulation

variable {m : Mesh ι} {P : ι → C(ℂ, M)} (h : IsTriangulation m P)

include h

theorem notMem_rim (e : ι × Fin 3) : e ∉ m.rim := by
  rw [show m.rim = ∅ from h.closed]; exact notMem_empty e

theorem side (e : ι × Fin 3) (t : ℝ) : m.side e t = edge e.2 t := by
  simp [Mesh.side, h.neg]

theorem fits {X : Type} {f : ι → ℂ → X} : m.Fits f ↔ ∀ e, ∀ t ∈ Icc (0 : ℝ) 1,
    f e.1 (edge e.2 t) = f (m.twin e).1 (edge (m.twin e).2 (1 - t)) := by
  simp only [Mesh.Fits, h.side]
  exact ⟨fun H e t ht ↦ H (h.notMem_rim e) t ht, fun H e _ t ht ↦ H e t ht⟩

theorem glue (e : ι × Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    P e.1 (edge e.2 t) = P (m.twin e).1 (edge (m.twin e).2 (1 - t)) :=
  h.fits.mp h.presents.fits e t ht

/-- The labels given by a path function are flat. -/
theorem isFlat_label (F : PathHom M G) : IsFlat m.twin (label P F) := by
  refine ⟨fun e ↦ F.map_reverse _ _ fun t ↦ ?_, fun i ↦ ?_⟩
  · have := h.glue (m.twin e) t.2
    rw [m.invol] at this
    exact this
  · let c (a : Fin 3) : Path (corner a) (corner (a + 1)) :=
      ⟨⟨fun t ↦ edge a t, (continuous_edge _).comp continuous_subtype_val⟩, by simp, by simp⟩
    have h1 (a : Fin 3) : (Path.Homotopic.Quotient.mk (c a)).map (P i) = .mk (edgePath P (i, a)) :=
      rfl
    have h2 : (((Path.Homotopic.Quotient.mk (c 0)).trans (.mk (c 1))).trans (.mk (c 2)) :
        Path.Homotopic.Quotient (corner 0) (corner 0)) = .refl _ := Subsingleton.elim _ _
    have h3 := congrArg (fun γ ↦ F.toFun (γ.map (P i))) h2
    simp only [πpath.map_trans, πpath.map_refl, F.map_refl] at h3
    rw [F.map_trans, F.map_trans] at h3
    exact h3

variable [Finite ι] [T2Space M]

/-- Let `r : E → M` be a covering with a point `s v` over every vertex `v`, such that the lift of
every edge that starts at a point `s v` ends at a point `s w`. Then `s` extends to a continuous
section of `r`. -/
theorem exists_section {E : Type} [TopologicalSpace E] {r : E → M} (hr : IsCoveringMap r)
    (s : ∀ x, Pfiber r x)
    (hs : ∀ e, hr.monodromy (.mk (edgePath P e)) (s (P e.1 (corner e.2))) =
      s (P e.1 (corner (e.2 + 1)))) :
    ∃ f : C(M, E), (∀ x, r (f x) = x) ∧ ∀ e : ι × Fin 3,
      f (P e.1 (corner e.2)) = s (P e.1 (corner e.2)) := by
  choose L hLc hLr hL0 using fun i ↦ exists_lift_patch (P i).continuous.continuousOn hr
    (corner_mem 0) (s (P i (corner 0))).2
  have hedge (i : ι) (a : Fin 3) : Continuous fun t : I ↦ L i (edge a t) :=
    (hLc i).comp_continuous ((continuous_edge _).comp continuous_subtype_val)
      fun t ↦ edge_mem a t.2
  have hstep (i : ι) (a : Fin 3) (ha : L i (corner a) = s (P i (corner a))) :
      L i (corner (a + 1)) = s (P i (corner (a + 1))) := by
    have h1 := monodromy_mk hr (edgePath P (i, a)) _ (hedge i a) fun t ↦ hLr i (edge_mem a t.2)
    have h2 : (⟨L i (edge a (0 : I)),
        (hLr i (edge_mem a (0 : I).2)).trans (edgePath P (i, a)).source⟩ :
        Pfiber r (P i (corner a))) = s (P i (corner a)) := Subtype.ext (by simpa using ha)
    have h3 := congrArg Subtype.val (h1.symm.trans ((congrArg _ h2).trans (hs (i, a))))
    simpa using h3
  have hcorner (i : ι) (a : Fin 3) : L i (corner a) = s (P i (corner a)) := by
    have h0 := hL0 i
    have h1 := hstep i 0 h0
    fin_cases a
    · exact h0
    · exact h1
    · exact hstep i 1 h1
  have hfits : m.Fits L := by
    refine h.fits.mpr fun e t ht ↦ ?_
    have h1 : (fun t : I ↦ L e.1 (edge e.2 t)) =
        fun t : I ↦ L (m.twin e).1 (edge (m.twin e).2 (σ t)) := by
      refine hr.eq_of_comp_eq (hedge _ _) ((hedge _ _).comp continuous_symm) (funext fun t ↦ ?_)
        0 ?_
      · change r _ = r _
        refine (hLr e.1 (edge_mem e.2 t.2)).trans ((h.glue e t.2).trans ?_)
        exact (hLr (m.twin e).1 (edge_mem _ (σ t).2)).symm
      · have h2 := h.glue e (t := 0) (by simp)
        simp only [sub_zero, edge_zero, edge_one] at h2
        simp only [Icc.coe_zero, edge_zero, unitInterval.symm_zero, Icc.coe_one, edge_one, hcorner]
        rw [h2]
    exact congrFun h1 ⟨t, ht⟩
  obtain ⟨f, hf⟩ := h.presents.desc hfits
  refine ⟨⟨f, h.presents.continuous_iff.mpr fun i ↦ (hLc i).congr (hf i)⟩, fun x ↦ ?_, fun e ↦ ?_⟩
  · obtain ⟨i, z, hz, rfl⟩ := h.presents.surj x
    exact (congrArg r (hf i hz)).trans (hLr i hz)
  · exact (hf e.1 (corner_mem _)).trans (hcorner _ _)

/-- A path function is determined on the paths between vertices by its values on the edges. -/
theorem pathHom_eq_of_label_eq [StronglyLocallyContractibleSpace M] (F F' : PathHom M G)
    (hF : label P F = label P F') (e e' : ι × Fin 3)
    (γ : Path.Homotopic.Quotient (P e.1 (corner e.2)) (P e'.1 (corner e'.2))) :
    F.toFun γ = F'.toFun γ := by
  let T : PathAction fun _ : M ↦ G :=
    { act γ := (Equiv.mulLeft (F.toFun γ)⁻¹).trans (Equiv.mulRight (F'.toFun γ))
      act_trans γ δ a := by simp [F.map_trans, F'.map_trans, mul_assoc] }
  obtain ⟨E, _, r, hr, ⟨i⟩⟩ := T.exists_covering
  obtain ⟨f, hf, hfv⟩ := h.exists_section hr (fun x ↦ i.e x 1) fun e ↦ by
    refine (i.commutes (.mk (edgePath P e)) 1).trans (congrArg (i.e _) ?_)
    change (F.toFun _)⁻¹ * 1 * F'.toFun _ = 1
    rw [mul_one, inv_mul_eq_one]
    exact congrFun hF e
  have h1 := Covering.monodromy_lift hr (.id M) f f.continuous hf γ
  rw [πpath.map_id] at h1
  have h2 (e : ι × Fin 3) : (⟨f (P e.1 (corner e.2)), hf _⟩ : Pfiber r (P e.1 (corner e.2))) =
      i.e _ 1 := Subtype.ext (hfv e)
  erw [h2, h2] at h1
  have h3 := (i.e _).injective ((i.commutes γ 1).symm.trans h1)
  change (F.toFun _)⁻¹ * 1 * F'.toFun _ = 1 at h3
  rwa [mul_one, inv_mul_eq_one] at h3

end IsTriangulation

end SectionConjecture.Standard.GeometricPi1
