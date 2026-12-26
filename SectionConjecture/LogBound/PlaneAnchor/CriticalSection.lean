import SectionConjecture.LogBound.PlaneAnchor.FibreInverse
import SectionConjecture.LogBound.PlaneAnchor.NodeChart

/-!
# The critical section of a family of plane equations

The gradient in the plane variables is holomorphic on the total space.
At an ordinary node its local inverse over the parameters carries the
zero section to the unique nearby critical point of each slice.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Topology

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {z : ℂ × ℂ} {p : B} {F : B × ℂ × ℂ → ℂ}

private def planePartial (F : B × ℂ × ℂ → ℂ) (a : ℂ × ℂ) (u : B × ℂ × ℂ) : ℂ :=
  fderiv ℂ (fun t => F (u.1, t)) u.2 a

private lemma analyticAt_planePartial (h : AnalyticAt ℂ F (p, z)) (a : ℂ × ℂ) :
    AnalyticAt ℂ (planePartial F a) (p, z) := by
  apply (((ContinuousLinearMap.apply ℂ ℂ ((0, a) : B × ℂ × ℂ)).analyticAt _).comp
    h.fderiv).congr
  filter_upwards [h.eventually_analyticAt] with ⟨s, t⟩ hu
  have he := hu.differentiableAt.hasFDerivAt.comp t (hasFDerivAt_prodMk_right s t)
  exact DFunLike.congr_fun he.fderiv.symm a

private lemma fderiv_planePartial (h : AnalyticAt ℂ F (p, z)) (a b : ℂ × ℂ) :
    fderiv ℂ (planePartial F a) (p, z) (0, b) =
      fderiv ℂ (fderiv ℂ (fun t => F (p, t))) z b a := by
  have hs : AnalyticAt ℂ (fun t => F (p, t)) z :=
    h.comp (analyticAt_const.prod analyticAt_id)
  have h₁ := (analyticAt_planePartial h a).differentiableAt.hasFDerivAt.comp z
    (hasFDerivAt_prodMk_right p z)
  have h₂ := (ContinuousLinearMap.apply ℂ ℂ a).hasFDerivAt.comp z
    hs.fderiv.differentiableAt.hasFDerivAt
  exact DFunLike.congr_fun (h₁.unique h₂) b

private lemma translated_hessian (f : ℂ × ℂ → ℂ) (z : ℂ × ℂ) :
    fderiv ℂ (fderiv ℂ (fun t => f (z + t))) 0 = fderiv ℂ (fderiv ℂ f) z := by
  have ht : fderiv ℂ (fun t => f (z + t)) = fun t => fderiv ℂ f (z + t) :=
    funext fun t => fderiv_comp_add_left z
  rw [ht, fderiv_comp_add_left, add_zero]

/-- The unique nearby critical point depends holomorphically on the parameters. -/
theorem critical_section [FiniteDimensional ℂ B] (h : AnalyticAt ℂ F (p, z))
    (hc : fderiv ℂ (fun t => F (p, t)) z = 0)
    (hn : ordinary (fun t => F (p, z + t))) :
    ∃ c : B → ℂ × ℂ, AnalyticAt ℂ c p ∧ c p = z ∧
      (∀ᶠ s in 𝓝 p, fderiv ℂ (fun t => F (s, t)) (c s) = 0) ∧
      ∀ᶠ u in 𝓝 (p, z), fderiv ℂ (fun t => F (u.1, t)) u.2 = 0 → c u.1 = u.2 := by
  let G (u : B × ℂ × ℂ) := (planePartial F (1, 0) u, planePartial F (0, 1) u)
  have zero (u : B × ℂ × ℂ) : G u = 0 ↔ fderiv ℂ (fun t => F (u.1, t)) u.2 = 0 := by
    let L := fderiv ℂ (fun t => F (u.1, t)) u.2
    change (L (1, 0), L (0, 1)) = (0, 0) ↔ L = 0
    constructor
    · intro he
      obtain ⟨hx, hy⟩ := Prod.mk.inj he
      apply ContinuousLinearMap.ext
      rintro ⟨x, y⟩
      have e : (x, y) = x • ((1, 0) : ℂ × ℂ) + y • ((0, 1) : ℂ × ℂ) := by
        simp [Prod.smul_mk]
      rw [e, map_add, map_smul, map_smul, hx, hy, smul_zero, smul_zero, zero_add]
      rfl
    · intro he
      rw [he]
      rfl
  have hg : AnalyticAt ℂ G (p, z) :=
    (analyticAt_planePartial h (1, 0)).prod (analyticAt_planePartial h (0, 1))
  have hi : Function.Injective (fun a : ℂ × ℂ => fderiv ℂ G (p, z) (0, a)) := by
    apply fibre_injective (analyticAt_planePartial h (1, 0)) (analyticAt_planePartial h (0, 1))
    simp only [fderiv_planePartial h]
    have hd := hn.2
    rw [translated_hessian (fun t => F (p, t)) z] at hd
    rwa [mul_comm _ (fderiv ℂ (fderiv ℂ (fun t => F (p, t))) z (1, 0) (0, 1))]
  obtain ⟨g, ha, hl, hr⟩ := fibre_inverse hg hi
  have hg₀ := (zero (p, z)).mpr hc
  have hl₀ : g (p, G (p, z)) = z := hl.self_of_nhds
  rw [hg₀] at ha hl₀ hr
  have hs : AnalyticAt ℂ (fun s => (s, (0 : ℂ × ℂ))) p := analyticAt_id.prod analyticAt_const
  refine ⟨fun s => g (s, 0), ha.comp_of_eq hs rfl, hl₀, ?_, ?_⟩
  · filter_upwards [hs.continuousAt.tendsto.eventually hr] with s he
    exact (zero (s, g (s, 0))).mp he
  · filter_upwards [hl] with u he hu
    rwa [(zero u).mpr hu] at he

end SectionConjecture.LogBound.PlaneAnchor.Node
