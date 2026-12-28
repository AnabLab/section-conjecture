import SectionConjecture.LogBound.TraceCharts.GrowthCover

/-!
# Local period parameters on a translated cover

Lift the projection of a continuous family through the exponential,
prescribing the period representative at the initial point.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open Filter Topology SAV AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Projection Projection.Geometry Vertical Trace TraceRows AV Counterexample.Coordinates
open PeriodBoxes

variable {F : Type} [Field F] [Algebra F ℂ] {A : AbVar F} {g : ℕ}
  (q : Origin A g) {Y : Type} [TopologicalSpace Y] {y₀ : Y} {D : Set Y}

/-- A local period representative for the entire projected germ. -/
theorem exists_period_parameter {R : Type} [CommRing R] (π : Sp R ⟶ (model A).alg.X)
    (hD : D ∈ 𝓝 y₀) (χ : Y → R →+* ℂ) (hχ : ∀ x, ContinuousOn (fun y => χ y x) D)
    (hg : ∀ y ∈ D, (model A).alg.π.pt (π.pt (Sp.pt (χ y))) = base F ℂ)
    {v₀ : Space g} (h₀ : π.pt (Sp.pt (χ y₀)) = ((model A).exp (base F ℂ) (q.lie v₀)).val) :
    ∃ (v : Y → Space g) (U : Set Y), U ∈ 𝓝 y₀ ∧ U ⊆ D ∧ v y₀ = v₀ ∧ ContinuousOn v U ∧
      ∀ y ∈ U, π.pt (Sp.pt (χ y)) = ((model A).exp (base F ℂ) (q.lie (v y))).val := by
  classical
  let := AGp.ExpTheory.assembled
  let p (y : Y) : (model A).pt (base F ℂ) := if h : y ∈ D then
    (model A).mkPt _ (hg y h) else 0
  have hp (y) (hy : y ∈ D) : (p y).val = π.pt (Sp.pt (χ y)) := by
    unfold p
    rw [dite_eq_left hy, AGp.val_mkPt]
  have hpc : ContinuousOn p D := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply AGp.isEmbedding_val.continuous_iff.mpr
    have hc : Continuous (fun y : D => Sp.pt (χ y.val)) :=
      Sp.continuous_pt fun x => (hχ x).domRestrict
    exact (π.continuous_pt.comp hc).congr fun y => (hp _ y.property).symm
  obtain ⟨e, he, h⟩ := AGp.isLocalHomeomorph_exp (model A) (base F ℂ) (q.lie v₀)
  have h0 : p y₀ = e (q.lie v₀) := by
    rw [← h]
    exact AGp.pt.ext ((hp y₀ (mem_of_mem_nhds hD)).trans h₀)
  let U := D ∩ p ⁻¹' e.target
  have hu : U ∈ 𝓝 y₀ :=
    inter_mem hD ((hpc.continuousAt hD).preimage_mem_nhds
      (e.open_target.mem_nhds (h0.symm ▸ e.map_source he)))
  refine ⟨fun y => q.lie.symm (e.symm (p y)), U, hu, Set.inter_subset_left, ?_, ?_, ?_⟩
  · change q.lie.symm (e.symm (p y₀)) = _
    rw [h0, e.left_inv he, LinearEquiv.symm_apply_apply]
  · exact q.lie.toContinuousLinearEquiv.symm.continuous.comp_continuousOn
      (e.continuousOn_symm.comp (hpc.mono Set.inter_subset_left) fun _ hy => hy.2)
  · intro y hy
    rw [← hp y hy.1, LinearEquiv.apply_symm_apply, h, e.right_inv hy.2]

variable {k : Type} [Field k] {G : AbVar k} {incl : F →+* k}
  (a : SFT.Cart (Sp.map incl) (model G).alg (model A).alg)
  {n N : ℕ} {V : Vertical.Universal G n} {U : TorusCharts.ScalarOpen V.family}
  {K L : Type} [Field K] [Field L] [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : TorusCharts.Centre U N K L} {J I H : Type} {D₁ : B.Paths J I H}
  {O : OriginChart G} {s : V.family.Normalized O} {τ : Type} {z : τ → O.R}
  {σ : k →+* ℂ} (C : D₁.OnCover s z σ)

local notation "N₁" => C.P.Cover B.ring
local notation "R₁" => Localization.Away C.P.d

omit [Algebra F ℂ] in
/-- The ground projection of a translated cover point only depends
on its values on constants. -/
theorem periodProjection_ground (χ : N₁ →+* ℂ) :
    (model A).alg.π.pt ((periodProjection a C).pt (Sp.pt χ)) =
      Sp.pt ((((χ.comp (algebraMap R₁ N₁)).comp (algebraMap O.R R₁)).comp
        (algebraMap k O.R)).comp incl) := by
  let j : Sp O.R ⟶ (model G).alg.X := O.emb
  have ho : j ≫ (model G).alg.π = Sp.map (algebraMap k O.R) := Over.w O.inclusion
  change (model A).alg.π.pt ((Sp.map (algebraMap R₁ N₁) ≫
    (Sp.map (algebraMap O.R R₁) ≫ j) ≫ a.hom).pt (Sp.pt χ)) = _
  rw [← Scheme.pt.pt_comp, Category.assoc, Category.assoc, a.over,
    Category.assoc, ← Category.assoc j, ho]
  rw [Scheme.pt.pt_comp, Scheme.pt.pt_comp, Scheme.pt.pt_comp, Sp.map_pt, Sp.map_pt,
    Sp.map_pt, Sp.map_pt, Sp.toRingHom_pt, Sp.toRingHom_pt, Sp.toRingHom_pt, Sp.toRingHom_pt]

/-- A family on the translated cover through the prescribed period
point admits a local parameter as soon as its ground embedding is fixed. -/
theorem exists_cover_period_parameter (hD : D ∈ 𝓝 y₀)
    (χ : Y → N₁ →+* ℂ) (hχ : ∀ x, ContinuousOn (fun y => χ y x) D)
    (hg : ∀ y ∈ D, ∀ t : k,
      χ y (algebraMap R₁ N₁ (algebraMap O.R R₁ (algebraMap k O.R t))) =
      χ y₀ (algebraMap R₁ N₁ (algebraMap O.R R₁ (algebraMap k O.R t))))
    {v₀ : Space g} (h₀ : (periodProjection a C).pt (Sp.pt (χ y₀)) =
      ((model A).exp (base F ℂ) (q.lie v₀)).val) :
    ∃ (v : Y → Space g) (W : Set Y), W ∈ 𝓝 y₀ ∧ W ⊆ D ∧ v y₀ = v₀ ∧ ContinuousOn v W ∧
      ∀ y ∈ W, (periodProjection a C).pt (Sp.pt (χ y)) =
        ((model A).exp (base F ℂ) (q.lie (v y))).val := by
  refine exists_period_parameter q (periodProjection a C) hD χ hχ ?_ h₀
  intro y hy
  have he : (model A).alg.π.pt ((periodProjection a C).pt (Sp.pt (χ y))) =
      (model A).alg.π.pt ((periodProjection a C).pt (Sp.pt (χ y₀))) := by
    rw [periodProjection_ground, periodProjection_ground]
    exact congrArg Sp.pt (RingHom.ext fun t => hg y hy (incl t))
  rw [he, h₀, AGp.pt.property]

end SectionConjecture.LogBound.TraceCharts
