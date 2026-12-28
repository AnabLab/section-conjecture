import SectionConjecture.LogBound.TraceCharts.MarkingCover

/-!
# One base point for the two physical windows

The arc starts at zero and the common argument starts at its
division representative. The continuation cover uses a single
default for evaluation away from the domain. On an open germ in
the domain either window can be read using that default.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open SAV AV OAI.NumberTheory.Transcendence Vertical Trace TraceRows Filter Topology

variable {k : Type} [Field k] {G : AbVar k} {O : OriginChart G}
  {g : ℕ}
  {n N : ℕ} {V : Vertical.Universal G n} {U : TorusCharts.ScalarOpen V.family}
  {K L : Type} [Field K] [Field L] [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B₀ : TorusCharts.Centre U N K L} {J I₀ H : Type} {D : B₀.Paths J I₀ H}
  {s : V.family.Normalized O} {ι : Type} {u : ι → O.R} {σ : k →+* ℂ}
  {C : D.OnCover s u σ} {Λ : Trace.Basis g} {S : Set (Space g)}

local notation "R" => Localization.Away C.P.d

namespace Evaluation

variable (ev : Evaluation C Λ S) {x y : Space g} (hx : x ∈ S) (hy : y ∈ S)

/-- On the period domain the fallback point is immaterial. -/
theorem ρ_eq {v : Space g} (hv : v ∈ S) : ev.ρ hx v = ev.ρ hy v := by
  apply IsLocalization.ringHom_ext (Submonoid.powers C.P.d)
  refine RingHom.ext fun a => ?_
  simp only [RingHom.comp_apply, ρ_algebraMap, ev.site_of_mem hv]

/-- Shrink the physical ray and change the default, keeping
the same marking at every position in the original numbering. -/
theorem change_origin {E : Type} [CommRing E] [Algebra R E]
    {h w : ℕ} {A : Type} (order : Fin h ≃ A × Fin w)
    (path : ℂ → Space g) (hp : ∀ᶠ z in 𝓝 0, path z ∈ S)
    (q : A → ℂ → E →+* ℂ) {V : Set ℂ} (hV : V ∈ 𝓝 0)
    (hQ : ∀ i f, ContinuousOn (fun z : ℂ => q (order i).1 z f) V)
    (ha : ∀ z ∈ V, ∃ e : Fin h ↪ Sol (ev.ρ hx (path z)) E × Fin w,
      ∀ i, (e i).1.toRingHom = q (order i).1 z ∧ (e i).2 = (order i).2) :
    ∃ V' ∈ 𝓝 (0 : ℂ), V' ⊆ V ∧
      (∀ i f, ContinuousOn (fun z : ℂ => q (order i).1 z f) V') ∧
      ∀ z ∈ V', ∃ e : Fin h ↪ Sol (ev.ρ hy (path z)) E × Fin w,
        ∀ i, (e i).1.toRingHom = q (order i).1 z ∧ (e i).2 = (order i).2 := by
  refine ⟨V ∩ path ⁻¹' S, inter_mem hV hp, Set.inter_subset_left,
    fun i f => (hQ i f).mono Set.inter_subset_left, fun z hz => ?_⟩
  rw [← ev.ρ_eq hx hy hz.2]
  exact ha z hz.1

end Evaluation
end SectionConjecture.LogBound.TraceCharts
