import SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
import OAI.NumberTheory.Transcendence.Geo.An.CP

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry MvPolynomial Set
open OAI.NumberTheory.Transcendence.Analytic

/-- Compactness over the closed parameter neighbourhood only. -/
theorem compact_plane {d : ℕ} {B : Type} [TopologicalSpace B]
    (D : Set (B × CP (Fin 3))) (K : Set B) (hk : IsCompact K)
    (c : B → Terms d → ℂ) (hc : ∀ m, ContinuousOn (fun b => c b m) K)
    (eq : ∀ b ∈ K, ∀ x v, PSpace.Rep x v →
      ((b, x) ∈ D ↔ eval v (form (c b)) = 0)) :
    IsCompact ((fun x : D => x.val.1) ⁻¹' K) := by
  let S := K ×ˢ Metric.sphere (0 : Fin 3 → ℂ) 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (hk.prod (isCompact_sphere 0 1))
  have hne (p : S) : p.val.2 ≠ 0 := ne_zero_of_mem_unit_sphere ⟨_, p.property.2⟩
  let g : S → ℂ := fun p => eval p.val.2 (form (c p.val.1))
  have hg : Continuous g := by
    have e : g = fun p => ∑ m, c p.val.1 m * eval p.val.2 (monomial m.val (1 : ℂ)) := by
      funext p
      simp [g, form, eval_monomial]
    rw [e]
    refine continuous_finsetSum _ fun m _ => ?_
    exact ((hc m).comp_continuous continuous_subtype_val.fst fun p => p.property.1).mul
      ((MvPolynomial.continuous_eval _).comp continuous_subtype_val.snd)
  let F : S → B × CP (Fin 3) := fun p => (p.val.1, CP.proj p.val.2)
  have hF : Continuous F := by
    refine continuous_subtype_val.fst.prodMk (continuous_iff_continuousAt.mpr fun p => ?_)
    exact ContinuousAt.comp (x := p) (CP.regAt_proj (k := .hol) (hne p)).continuousAt
      continuous_subtype_val.snd.continuousAt
  have hZ : IsCompact (F '' (g ⁻¹' {0})) :=
    (isClosed_singleton.preimage hg).isCompact.image hF
  rw [Subtype.isCompact_iff]
  convert hZ using 1
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨w, hw, hn⟩ := CP.exists_rep_norm x.val.2 one_pos
    exact ⟨⟨(x.val.1, w), hx, mem_sphere_zero_iff_norm.mpr hn⟩, (eq _ hx _ _ hw).mp x.property,
      Prod.ext rfl (CP.proj_of_rep hw)⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨F p, (eq _ p.property.1 _ _ (CP.rep_proj (hne p))).mpr hp⟩, p.property.1, rfl⟩

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
