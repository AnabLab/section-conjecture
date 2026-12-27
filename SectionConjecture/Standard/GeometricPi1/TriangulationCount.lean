import SectionConjecture.Standard.GeometricPi1.LabelBundle

/-!
# Homomorphisms from the fundamental group of a triangulated surface

For a connected triangulated surface `M` with `V` vertices and a finite group `G`, the number of
flat labellings is `#Hom(π₁(M), G) · |G| ^ (V - 1)` (`IsTriangulation.card_isFlat_eq`). Together
with `card_isFlat` this gives a formula for `#Hom(π₁(M), G)` in terms of the numbers of vertices,
edges and triangles (`IsTriangulation.card_hom_fundamentalGroup`).
-/

noncomputable section

open Set Function Topology unitInterval
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh

namespace SectionConjecture.Standard.GeometricPi1

variable {M G ι : Type} [TopologicalSpace M] [Group G]

/-- The vertex at the beginning of an oriented edge. -/
def vertex (P : ι → C(ℂ, M)) (e : ι × Fin 3) : M := P e.1 (corner e.2)

/-- The path function with given values on the loops at `x₀` and on a system of paths from `x₀`
to the other points. -/
def pathHomOfHom [PathConnectedSpace M] {x₀ : M} (f : FundamentalGroup M x₀ →* G) (t : M → G) :
    PathHom M G where
  toFun {x y} γ := (t x)⁻¹ * (f (((ProPath.route (PathConnectedSpace.joined x₀ x)).trans γ).trans
    (ProPath.route (PathConnectedSpace.joined x₀ y)).symm))⁻¹ * t y
  map_trans {x y z} γ δ := by
    let c (x : M) := ProPath.route (PathConnectedSpace.joined x₀ x)
    have h1 : f (((c x).trans (γ.trans δ)).trans (c z).symm) =
        f (((c y).trans δ).trans (c z).symm) * f (((c x).trans γ).trans (c y).symm) := by
      rw [← map_mul, FundamentalGroup.mul_def]
      congr 1
      simp
    change (t x)⁻¹ * (f (((c x).trans (γ.trans δ)).trans (c z).symm))⁻¹ * t z =
      (t x)⁻¹ * (f (((c x).trans γ).trans (c y).symm))⁻¹ * t y *
        ((t y)⁻¹ * (f (((c y).trans δ).trans (c z).symm))⁻¹ * t z)
    rw [h1]
    group

section

variable [PathConnectedSpace M] {x₀ : M} (f : FundamentalGroup M x₀ →* G) {t : M → G}
  (ht : t x₀ = 1)

include ht

theorem pathHomOfHom_loop (γ : Path.Homotopic.Quotient x₀ x₀) :
    (pathHomOfHom f t).toFun γ = (f γ)⁻¹ := by
  simp [pathHomOfHom, ht]

theorem pathHomOfHom_route (x : M) :
    (pathHomOfHom f t).toFun (ProPath.route (PathConnectedSpace.joined x₀ x)) = t x := by
  have h1 : f (.refl x₀) = 1 := map_one f
  simp [pathHomOfHom, ht, h1]

end

namespace IsTriangulation

variable {m : Mesh ι} {P : ι → C(ℂ, M)} (h : IsTriangulation m P)

include h

theorem vertex_nextEdge_twin (e : ι × Fin 3) : vertex P (nextEdge (m.twin e)) = vertex P e := by
  have := h.glue e (t := 0) (by simp)
  simp only [sub_zero, edge_zero, edge_one] at this
  exact this.symm

theorem twin_ne (e : ι × Fin 3) : m.twin e ≠ e := by
  intro he
  have h1 := h.vertex_nextEdge_twin e
  rw [he] at h1
  have h2 := corner_injective (h.inj e.1 (corner_mem _) (corner_mem _) h1)
  simp [nextEdge] at h2

theorem exists_eq_comp_vertex {X : Type} (a : ι × Fin 3 → X)
    (ha : ∀ e, a (nextEdge (m.twin e)) = a e) {e e' : ι × Fin 3}
    (he : vertex P e = vertex P e') : a e = a e' := by
  let f (i : ι) (z : ℂ) : Set X := {x | ∃ c, z = corner c ∧ x = a (i, c)}
  have key (e : ι × Fin 3) (t : ℝ) :
      f e.1 (edge e.2 t) ⊆ f (m.twin e).1 (edge (m.twin e).2 (1 - t)) := by
    rintro _ ⟨c, hc, rfl⟩
    have h1 : wt (edge e.2 t) c = 1 := by rw [hc]; simp
    rcases trichotomy3 e.2 c with rfl | rfl | rfl
    · rw [wt_edge_first] at h1
      obtain rfl : t = 0 := by linarith
      exact ⟨(m.twin e).2 + 1, by simp, (ha e).symm⟩
    · rw [wt_edge_second] at h1
      subst h1
      refine ⟨(m.twin e).2, by simp, ?_⟩
      have := ha (m.twin e)
      rw [m.invol] at this
      exact this
    · rw [wt_edge_third] at h1
      exact absurd h1 zero_ne_one
  have hfits : m.Fits f := by
    refine h.fits.mpr fun e t _ ↦ (key e t).antisymm ?_
    have := key (m.twin e) (1 - t)
    rwa [m.invol, sub_sub_cancel] at this
  have h1 : f e.1 (corner e.2) = f e'.1 (corner e'.2) :=
    hfits.rel (h.presents.inj (corner_mem _) (corner_mem _) he)
  obtain ⟨c, hc, h2⟩ := h1.le ⟨e.2, rfl, rfl⟩
  rw [← corner_injective hc] at h2
  exact h2

variable [Finite ι] [T2Space M]

theorem eq_of_twin [PreconnectedSpace M] {X : Type} (b : ι → X)
    (hb : ∀ e, b (m.twin e).1 = b e.1) (i j : ι) : b i = b j := by
  let : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  obtain ⟨f, hf⟩ := h.presents.desc (f := fun i _ ↦ b i) (h.fits.mpr fun e _ _ ↦ (hb e).symm)
  have hc : Continuous f := h.presents.continuous_iff.mpr fun i ↦
    (continuousOn_const (c := b i)).congr (hf i)
  have h1 := PreconnectedSpace.constant ‹_› hc (x := P i (corner 0)) (y := P j (corner 0))
  exact (hf i (corner_mem 0)).symm.trans (h1.trans (hf j (corner_mem 0)))

variable [PathConnectedSpace M] [StronglyLocallyContractibleSpace M] [Finite G]

omit [Finite G] in
/-- Flat labellings, homomorphisms and gauge transformations. -/
theorem exists_isFlat_equiv (e₀ : ι × Fin 3) :
    Nonempty ((FundamentalGroup M (vertex P e₀) →* G) ×
      ({v : range (vertex P) // v.1 ≠ vertex P e₀} → G) ≃
        {l : ι × Fin 3 → G // IsFlat m.twin l}) := by
  classical
  let x₀ := vertex P e₀
  let ext (t : {v : range (vertex P) // v.1 ≠ x₀} → G) (x : M) : G :=
    if H : ∃ hx : x ∈ range (vertex P), x ≠ x₀ then t ⟨⟨x, H.1⟩, H.2⟩ else 1
  have hext (t) : ext t x₀ = 1 := by simp [ext]
  let Ψ (x : (FundamentalGroup M x₀ →* G) × ({v : range (vertex P) // v.1 ≠ x₀} → G)) :
      {l : ι × Fin 3 → G // IsFlat m.twin l} :=
    ⟨label P (pathHomOfHom x.1 (ext x.2)), h.isFlat_label _⟩
  refine ⟨Equiv.ofBijective Ψ ⟨?_, ?_⟩⟩
  · rintro ⟨f, t⟩ ⟨f', t'⟩ H
    have h1 := h.pathHom_eq_of_label_eq (pathHomOfHom f (ext t)) (pathHomOfHom f' (ext t'))
      (congrArg Subtype.val H)
    refine Prod.ext (MonoidHom.ext fun γ ↦ ?_) (funext fun v ↦ ?_)
    · have h2 : (f γ)⁻¹ = (f' γ)⁻¹ := (pathHomOfHom_loop f (hext t) γ).symm.trans
        ((h1 e₀ e₀ γ).trans (pathHomOfHom_loop f' (hext t') γ))
      exact inv_injective h2
    · obtain ⟨⟨_, e, rfl⟩, he⟩ := v
      have h2 : ext t (vertex P e) = ext t' (vertex P e) :=
        (pathHomOfHom_route f (hext t) _).symm.trans
          ((h1 e₀ e _).trans (pathHomOfHom_route f' (hext t') _))
      have h3 (t) : ext t (vertex P e) = t ⟨⟨vertex P e, e, rfl⟩, he⟩ :=
        dite_eq_left ⟨⟨e, rfl⟩, he⟩
      exact (h3 t).symm.trans (h2.trans (h3 t'))
  · rintro ⟨l, hl⟩
    obtain ⟨F, rfl⟩ := h.exists_pathHom hl
    let f : FundamentalGroup M x₀ →* G := MonoidHom.mk' (fun γ ↦ (F.toFun γ)⁻¹) fun γ δ ↦ by
      rw [FundamentalGroup.mul_def, F.map_trans, mul_inv_rev]
    let t (v : {v : range (vertex P) // v.1 ≠ x₀}) : G :=
      F.toFun (ProPath.route (PathConnectedSpace.joined x₀ v.1.1))
    have ht (e : ι × Fin 3) : ext t (vertex P e) =
        F.toFun (ProPath.route (PathConnectedSpace.joined x₀ (vertex P e))) := by
      by_cases H : vertex P e = x₀
      · have h2 : ∀ x, x = x₀ → ext t x =
            F.toFun (ProPath.route (PathConnectedSpace.joined x₀ x)) := by
          rintro _ rfl
          rw [hext]
          erw [ProPath.route_self, F.map_refl]
        exact h2 _ H
      · exact dite_eq_left ⟨⟨e, rfl⟩, H⟩
    refine ⟨⟨f, t⟩, Subtype.ext (funext fun e ↦ ?_)⟩
    change (ext t (vertex P e))⁻¹ * (f _)⁻¹ * ext t (vertex P (nextEdge e)) = _
    rw [ht, ht]
    change _ * (F.toFun _)⁻¹⁻¹ * _ = _
    rw [inv_inv, F.map_trans, F.map_trans, F.map_symm]
    let r (x : M) : G := F.toFun (ProPath.route (PathConnectedSpace.joined x₀ x))
    change (r (vertex P e))⁻¹ * (r (vertex P e) * F.toFun (.mk (edgePath P e)) *
      (r (vertex P (nextEdge e)))⁻¹) * r (vertex P (nextEdge e)) = F.toFun (.mk (edgePath P e))
    group

/-- The number of homomorphisms is finite. -/
theorem finite_hom (e₀ : ι × Fin 3) : Finite (FundamentalGroup M (vertex P e₀) →* G) := by
  obtain ⟨e⟩ := h.exists_isFlat_equiv (G := G) e₀
  exact Finite.of_injective (fun f ↦ e (f, 1)) fun f f' H ↦
    congrArg Prod.fst (e.injective H)

omit [Finite G] in
/-- The number of flat labellings. -/
theorem card_isFlat_eq (e₀ : ι × Fin 3) :
    Nat.card {l : ι × Fin 3 → G // IsFlat m.twin l} =
      Nat.card (FundamentalGroup M (vertex P e₀) →* G) *
        Nat.card G ^ (Nat.card (range (vertex P)) - 1) := by
  classical
  obtain ⟨e⟩ := h.exists_isFlat_equiv (G := G) e₀
  have := Fintype.ofFinite (range (vertex P))
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_fun]
  congr 2
  have h1 : Nat.card {v : range (vertex P) // v.1 ≠ vertex P e₀} =
      Nat.card {v : range (vertex P) // v ≠ ⟨vertex P e₀, e₀, rfl⟩} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun v ↦ by simp [Subtype.ext_iff])
  rw [h1, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]

end IsTriangulation

end SectionConjecture.Standard.GeometricPi1
